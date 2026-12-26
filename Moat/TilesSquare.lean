module

public import Moat.DriftScale

/-! # Relative error of a sampled reciprocal
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tiles

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ
open LZ.Mid
variable {x a b r t : ℝ} {p q k : Momentum}
set_option exponentiation.threshold 5000
open Drift

theorem radial_sq (h : Small x) (ha : 0 < a) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (he : |r-t| ≤ x^30*a) : |r^2-t^2| ≤ x^28*(t^2+a^2) := by
  have hx := h.pos
  have hu := mul_le_of_le_one_left ha.le (h.cap 30)
  have hv := le_of_abs_le he
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg hr ht)]
  refine (mul_le_mul (show r+t ≤ 2*t+a by linarith) he (abs_nonneg _) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (h.drop (i := 28) (j := 30) (C := 2)) (by positivity : 0 ≤ t^2+a^2))
  rw [show (2*t+a)*(x^30*a) = x^30*((2*t+a)*a) by ring, mul_assoc 2, mul_comm 2]
  have hq : (2*t+a)*a ≤ (t^2+a^2)*2 := by nlinarith [sq_nonneg (a-t)]
  nlinarith only [mul_le_mul_of_nonneg_left hq (pow_nonneg hx.le 30)]

theorem inverse (h : Small x) (ht : 0 < t) (he : |r-t| ≤ x^24*t) :
    |1/r - 1/t| ≤ x^23 * (1/t) := by
  have hx := h.pos
  have hv : 2 * x^24 ≤ 1 := by simpa using h.drop (C := 2) (i := 0) (j := 24)
  have hu : t ≤ 2*r := by nlinarith [(abs_le.mp he).1]
  have hr : 0 < r := by linarith
  rw [div_sub_div _ _ hr.ne' ht.ne',one_mul,mul_one,abs_div,
    abs_of_pos (mul_pos hr ht),abs_sub_comm]
  refine (div_le_div_of_nonneg_right he (by positivity : 0 ≤ r*t)).trans ?_
  field_simp
  nlinarith [h.size]

end Tiles
end Moat
