module

public import Moat.LimeCycle

/-! # Exchange errors without a loss of the leading logarithm
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Lime
open Moat.Chords Moat.PairLog
variable {L : ℕ} [NeZero L] {k l v q P : Site L}
    {r w a σ t τ e δ α B D : ℝ}
    {E : Type*} [NormedAddCommGroup E]
    {U V : Site L → Site L → E} {F : Site L → Site L → Site L → E}
local notation "𝑉" => volume L
local notation "𝑐" => (2/𝑉^2)

omit [NeZero L] in
theorem scaled (hw : 0 < w) (ht : 0 < τ) (σ : ℝ) (k l v : Site L) (x y : ℝ) :
    2*(x*y*propagator σ k l v) ≤
      τ*(tax w v*Track.weight w k*x^2*propagator σ k l v)+
      1/τ*(tax w k*Track.weight w v*y^2*propagator σ k l v) := by
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add τ,←mul_assoc τ (1/τ),mul_one_div_cancel ht.ne',one_mul]
  linarith only [mul_le_mul_of_nonneg_right (PairLog.cross hw v k (τ*x) y) (prop_pos σ k l v)]

theorem young (hw : 0 < w) (ht : 0 < τ) (σ : ℝ) (U V : Site L → Site L → E) :
    2*exchange σ U V ≤ τ*levy σ w U+1/τ*levy σ w V := by
  have hv := volume_pos L
  rw [exchange,levy,levy,←swapped (fun k l v =>
    tax w v*Track.weight w k*‖V (k+l) v‖^2*propagator σ k l v),
    mul_left_comm 2,mul_left_comm τ,mul_left_comm (1/τ),←mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [total,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun k _ => sum_le_sum fun l _ => sum_le_sum fun v _ => ?_
  rw [add_comm v l,show propagator σ v l k = propagator σ k l v by
    unfold propagator sumSq;ring_nf]
  exact scaled hw ht σ k l v _ _

theorem expand (σ : ℝ) (U V : Site L → Site L → E) :
    exchange σ U U ≤ exchange σ V V + 2*exchange σ V (U-V) + exchange σ (U-V) (U-V) := by
  have hv := volume_pos L
  rw [show 2*exchange σ V (U-V) = exchange σ V (U-V)+exchange σ (U-V) V by
    rw [swap σ (U-V) V,two_mul]]
  unfold exchange
  rw [←mul_add,←mul_add,←mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [total,←sum_add_distrib]
  refine sum_le_sum fun k _ => sum_le_sum fun l _ => sum_le_sum fun v _ => ?_
  simp only [Pi.sub_apply,←add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (prop_pos ..)
  have h (P v : Site L) : ‖U P v‖ ≤ ‖V P v‖+‖U P v-V P v‖ := by
    linarith only [norm_sub_norm_le (U P v) (V P v)]
  exact (mul_le_mul (h (k+l) v) (h (l+v) k) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem stability (hw : 0 < w) (ht : 0 < τ) (σ : ℝ) (U V : Site L → Site L → E) :
    2*exchange σ U U ≤ 2*exchange σ V V + 2*τ*levy σ w V +
      (2+2/τ)*levy σ w (U-V) := by
  have hx := young hw (by norm_num : (0:ℝ) < 1) σ (U-V) (U-V)
  have hy := young hw ht σ V (U-V)
  rw [div_eq_mul_inv] at hy ⊢
  linarith only [expand σ U V,hx,hy]

end Lime
end Moat
