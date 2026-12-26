module

public import Moat.LimeLead

/-! # One spectator charge for both signed diagonal and exchange errors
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

def charge (α σ w : ℝ) (v : Site L) :=
  π*10^70*(tax w v*PairLog.loss (transverseMin α v) w (PairLog.radius σ v))

def envelope (α e σ w : ℝ) (P v : Site L) :=
  charge α σ w v / (π*jacobian α (e*α/10^9) σ P)

omit [NeZero L] in
theorem charge_nonneg (hw : 0 < w) (hσ : 0 < σ) (hα : 0 < α) (hα' : α ≤ 1)
    (v : Site L) : 0 ≤ charge α σ w v := by
  obtain ⟨ht,ht'⟩ := transverseMin_pos hα hα' v
  exact mul_nonneg (by positivity) (mul_nonneg (tax_nonneg ..) (Flux.loss_pos hw hσ ht ht' _))

theorem cover (ht : 0 < transverseMin α v) (hj : transverseMin α v ≤ 𝑱 P) (w : ℝ) :
    toll σ w (𝑱 P) v ≤ envelope α e σ w P v := by
  have hr := ht.trans_le hj
  have h₁ : PairLog.loss (𝑱 P) w (PairLog.radius σ v) ≤
      PairLog.loss (transverseMin α v) w (PairLog.radius σ v) :=
    add_le_add (add_le_add le_rfl (log_le_log (by positivity)
      (one_div_le_one_div_of_le ht hj))) le_rfl
  unfold toll envelope charge
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (tax_nonneg ..))
    (by positivity : 0 ≤ 10^70/𝑱 P)).trans_eq ?_
  field_simp

theorem active (hσ : 0 < σ) (hσ' : σ ≤ 1) (hw : 0 < w) (hw' : w ≤ 1)
    (he : 0 ≤ e) (he' : e ≤ 1) (he₀ : e*log (1/w) ≤ 1)
    (hs : Atlas.step L ≤ e*σ) (hm : 1 ≤ σ*L) (hL : 1 ≤ w*L)
    (s : Compass.Grid L α 𝜂 t ρ σ) (hQ : Reads α 𝜂 t b W Q) (hb : b+𝜂 ≤ α)
    (ht : ∀ j h v, Q j h v ≠ 0 → 10^16*PairLog.radius σ v ≤ α^2)
    (P v : Site L) (hu : 𝑼 P v ≠ 0) :
    left σ w P v ≤ envelope α e σ w P v ∧
    direct σ P v - principal α e σ w P v ≤ envelope α e σ w P v := by
  obtain ⟨j,i,hi,hj⟩ := Flux.witness hu
  obtain ⟨o,k,l,hh,heq⟩ := hQ.arc s hi hj
  have h₀ := cover (s.angle.trans_le (le_max_left _ _)) (hQ.active s hb hi hj) w
  have hT := ht _ _ _ hj
  have h₁ := Lime.arc hσ hσ' hw he he' hm hL s.angle hT hh
  have h₂ := PairLog.arc hσ hσ' hw hw' he he' he₀ hs hm hL s.angle hT hh
  rw [heq] at h₁ h₂
  refine ⟨h₁.trans h₀,le_trans ?_ h₀⟩
  rw [sub_le_iff_le_add',principal,rate,toll]
  exact (domination ..).trans h₂

end Lime
end Moat
