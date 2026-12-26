module

public import Moat.LimeTransfer
public import Moat.LimeEnvelope

/-! # The trimer price with only the integrated spectator tail outside the comparison region
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Lime
open Moat.Chords Moat.PairLog Moat.Shear Moat.Compass
variable {L : ℕ} [NeZero L] {k l v q P : Site L}
    {r w a σ t τ e δ α B D A b ρ : ℝ}
    {E I H : Type} [Fintype I] [Fintype H] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U V : Site L → Site L → E} {m J g : Site L → Site L → ℝ}
    {W : Site L → I × H → ℝ} {Q : I → H → Site L → ℝ} {T : Skein.Input L I E}
local notation "𝑉" => volume L
local notation "𝜂" => (e*α/10^9)
local notation "𝑼" => Flux.source (Flux.collapse W Q) T
local notation "𝑱" => jacobian α 𝜂 σ

variable {Ω : Site L → Prop} {G X Y : ℝ}

local notation "𝑮" => envelope α e σ w
local notation "𝑹" => principal α e σ w

def pool (A B : ℝ) (T : Skein.Input L I E) :=
  2/𝑉*(A*(B*∑ y, ∑ j, ‖T y j‖^2))

def outside (Ω : Site L → Prop) (f : Site L → ℝ) (v : Site L) :=
  if Ω v then 0 else f v

omit [NeZero L] in
theorem penalty_le {G' B' X' Y' : ℝ} (ht : 0 < τ) (hd : 0 < δ) (hD : 0 ≤ D)
    (hg : G ≤ G') (hb : B ≤ B') (hx : X ≤ X') (hy : Y ≤ Y') :
    penalty τ δ D G B X Y ≤ penalty τ δ D G' B' X' Y' :=
  add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hg (by positivity))
    (mul_le_mul_of_nonneg_left hb (by positivity))) (mul_le_mul_of_nonneg_left hx (by positivity)))
    (mul_le_mul_of_nonneg_left hy (by positivity))

theorem flux {K : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1) (hw : 0 < w) (hw' : w ≤ 1)
    (he : 0 ≤ e) (he' : e ≤ 1) (he₀ : e*log (1/w) ≤ 1)
    (hs : Atlas.step L ≤ e*σ) (hm : 1 ≤ σ*L) (hL : 1 ≤ w*L)
    (hα' : α ≤ 1) (ha : 0 ≤ a) (hA : 0 ≤ A)
    (s : Compass.Grid L α 𝜂 t ρ σ)
    (hW : Sheets α 𝜂 t A W) (hQ : Reads α 𝜂 t b W Q) (hb : b+𝜂 ≤ α)
    (ht : ∀ j h v, Q j h v ≠ 0 → 10^16*PairLog.radius σ v ≤ α^2)
    (hf : ∀ k q, |m k q| ≤ 1)
    (hc : ∀ j, Flux.tally (fun _ => 1) Q j ≤ K)
    (hg : ∀ j, Flux.tally (charge α σ w) Q j ≤ G)
    (ho : ∀ j, Flux.tally (outside Ω (charge α σ w)) Q j ≤ B)
    (hτ : 0 < τ) (hd : 0 < δ) (hD : 0 ≤ D)
    (hv : ∀ P v, V P v ≠ 0 → Ω v ∧ left σ w P v ≤ D ∧ |direct σ P v - 𝑹 P v| ≤ D)
    (hu : ∀ P v, 𝑼 P v ≠ 0 → Ω v → 𝑮 P v ≤ D)
    (hx : bill (mask Ω) V ≤ X) (hy : bill (mask Ω) (𝑼-V) ≤ Y) :
    PairLog.weighted a σ (Flux.outgoing m 𝑼) ≤
      pool ((1+e)*A) (log (1/w)*K) T + contact (3*a) 𝑼 +
      (bill (fun P v => direct σ P v-𝑹 P v) V + 2*Lime.exchange σ V V) +
      penalty τ δ D (pool ((1+e)*A) G T) (pool ((1+e)*A) B T) X Y := by
  have h₀ := sheets he hA s hW hQ
  have hp := charge_nonneg (L:=L) hw hσ s.angle hα'
  have h₁ : bill 𝑮 𝑼 ≤ pool ((1+e)*A) G T :=
    reserve (J:=fun P _ => 𝑱 P) (by positivity) h₀ hp hg
  have h₂ : bill (tail Ω 𝑮) 𝑼 ≤ pool ((1+e)*A) B T := by
    have hh : tail Ω 𝑮 = fun P v => outside Ω (charge α σ w) v/(π*𝑱 P) := by
      funext P v
      unfold tail outside envelope
      split <;> simp
    rw [hh]
    refine reserve (J:=fun P _ => 𝑱 P) (by positivity) h₀ ?_ ho
    intro v
    unfold outside
    split
    · exact le_rfl
    exact hp v
  refine (transfer (g:=𝑮) (m:=𝑹) (Ω:=Ω) (V:=V) hσ hw ha hτ hd hD
    (Flux.contract hf 𝑼) (fun P v h => (hv P v h).1) ?_ (fun P v h => (hv P v h).2)).trans
    (add_le_add (add_le_add (add_le_add (leading hw hw' he hA s hW hQ hc) le_rfl) le_rfl)
      (penalty_le hτ hd hD h₁ h₂ hx hy))
  intro P v h
  obtain ⟨h₃,h₄⟩ := active hσ hσ' hw hw' he he' he₀ hs hm hL s hQ hb ht P v h
  exact ⟨h₃,h₄,hu P v h⟩

end Lime
end Moat
