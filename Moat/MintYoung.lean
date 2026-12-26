module

public import Moat.MintDisk

/-! # A two-sided estimate with no logarithm for a mixed exchange
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Mint
open Moat.Shear Moat.Chords Moat.PairLog
variable {L : ℕ} [NeZero L] {k l v q P ζ : Site L}
    {r w a σ t τ e δ α β R C D : ℝ}
    {E : Type} [NormedAddCommGroup E]
    {U V W : Site L → Site L → E} {F G : Site L → Site L → Site L → E}
    {m : Site L → Site L → ℝ}
local notation "𝑉" => volume L
local notation "𝑐" => (2/𝑉^2)

open Moat.Lime Moat.Anise
local notation "𝑴" => (PairLog.contact 1)

theorem scalar (ht : 0 < τ) (x y : ℝ) :
    2*(x*y) ≤ τ*x^2+(1/τ)*y^2 := by
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add τ,←mul_assoc τ (1/τ),mul_one_div_cancel ht.ne',one_mul]
  linarith only [sq_nonneg (τ*x-y)]

theorem two (ht : 0 < τ) (hb : 0 < β) (hW : Near R β W)
    (σ : ℝ) (U : Site L → Site L → E) :
    2*exchange σ W U ≤ τ*diagonal σ W + 1/τ*fee β R U := by
  have hv := volume_pos L
  rw [Lime.exchange,diagonal,fee,mul_left_comm 2,mul_left_comm τ,mul_left_comm (1/τ),←mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [total,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun k _ => sum_le_sum fun l _ => sum_le_sum fun v _ => ?_
  by_cases h : W (k+l) v = 0
  · simp only [h,norm_zero,zero_mul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      mul_zero,zero_add]
    unfold cost
    split <;> positivity
  obtain ⟨h₁,h₂⟩ := hW _ _ h
  have he : k+l ∈ Aperture.disk L R := mem_filter.mpr ⟨mem_univ _,h₁⟩
  rw [cost,ite_eq_left he,←mul_assoc 2,←mul_assoc τ,←mul_assoc (1/τ)]
  refine (mul_le_mul_of_nonneg_right (scalar ht _ _) (prop_pos σ k l v)).trans ?_
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((bound hb h₂ σ _ _).trans (Briar.radial_le hb _)) (by positivity))

theorem mixed (ht : 0 < τ) (hb : 0 < β) (hR : 0 < R) (hu : R ≤ 1/2)
    (hl : 1 ≤ R*L) (hl' : 1 ≤ β*L) (hW : Near R β W)
    (σ : ℝ) (U : Site L → Site L → E) :
    2*exchange σ W U ≤ τ*(32/β*𝑴 W) + 1/τ*(36*R^2/β^2*𝑴 U) :=
  (two ht hb hW σ U).trans (add_le_add
    (mul_le_mul_of_nonneg_left (height_le hb hl' hW σ) ht.le)
    (mul_le_mul_of_nonneg_left (fee_le hb hR hu hl U) (by positivity)))

end Mint
end Moat
