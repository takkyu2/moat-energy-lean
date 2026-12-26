module

public import Moat.CottonResult

/-! # Charging the restricted pair costs before and after endpoint replacement
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Aloe

open Moat.Lime Moat.Chords Moat.PairLog Moat.Shear Moat.Compass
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

local notation "𝑮" => Lime.envelope α e σ w
local notation "𝑹" => Lime.principal α e σ w

theorem source (hσ : 0 < σ) (hσ' : σ ≤ 1) (hw : 0 < w) (hw' : w ≤ 1)
    (he : 0 ≤ e) (he' : e ≤ 1) (he₀ : e*log (1/w) ≤ 1)
    (hs : Atlas.step L ≤ e*σ) (hm : 1 ≤ σ*L) (hL : 1 ≤ w*L)
    (hα' : α ≤ 1) (hA : 0 ≤ A)
    (s : Compass.Grid L α 𝜂 t ρ σ)
    (hW : Sheets α 𝜂 t A W) (hQ : Reads α 𝜂 t b W Q) (hb : b+𝜂 ≤ α)
    (ht : ∀ j h v, Q j h v ≠ 0 → 10^16*PairLog.radius σ v ≤ α^2)
    (hg : ∀ j, Flux.tally (Lime.charge α σ w) Q j ≤ G)
    (ho : ∀ j, Flux.tally (outside Ω (Lime.charge α σ w)) Q j ≤ B)
    (hv : ∀ P v, V P v ≠ 0 → Ω v ∧ left σ w P v ≤ D)
    (hu : ∀ P v, 𝑼 P v ≠ 0 → Ω v → 𝑮 P v ≤ D)
    : Lime.levy σ w 𝑼 ≤ pool ((1+e)*A) G T ∧
    Lime.levy σ w (𝑼-V) ≤ pool ((1+e)*A) B T + D*Lime.bill (mask Ω) (𝑼-V) := by
  have h₀ := sheets he hA s hW hQ
  have hp := charge_nonneg (L:=L) hw hσ s.angle hα'
  have h₁ : bill 𝑮 𝑼 ≤ pool ((1+e)*A) G T :=
    reserve (J:=fun P _ => 𝑱 P) (by positivity) h₀ hp hg
  have h₂ : bill (tail Ω 𝑮) 𝑼 ≤ pool ((1+e)*A) B T := by
    have hh : tail Ω 𝑮 = fun P v => outside Ω (Lime.charge α σ w) v/(π*𝑱 P) := by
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

  have ha (P v) (hz : 𝑼 P v ≠ 0) : left σ w P v ≤ 𝑮 P v :=
    (Lime.active hσ hσ' hw hw' he he' he₀ hs hm hL s hQ hb ht P v hz).1
  rw [Lime.row,Lime.row]
  refine ⟨(bill_le ha).trans h₁,?_⟩
  exact (Lime.residual (fun P v hz => (hv P v hz).1)
    (fun P v hz => ⟨ha P v hz,hu P v hz⟩) (fun P v hz => (hv P v hz).2)).trans
      (add_le_add h₂ le_rfl)

end Aloe
end Moat
