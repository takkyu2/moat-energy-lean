module

public import Moat.DriftCover

/-! # A relative comparison of the two radial denominators after recentering
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Drift

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ
open LZ.Mid
variable {x a b r t : ℝ} {p q k : Momentum}
set_option exponentiation.threshold 5000
variable {v : Bool → Momentum} {d : Bool}

theorem leg (h : Params x p q) (hv : Roots x p q v) (d : Bool) (k : Momentum) :
    |g (k+v d) - g k| ≤ 6*x^300 * ‖k - center q d‖ := by
  have he := translated_zero (center_zero h.mem d) (hv.zero d) (k-center q d)
  rw [show center q d + v d + (k-center q d) = k+v d by abel,add_sub_cancel] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hv.size d) (by norm_num)) (norm_nonneg _))

theorem radial (h : Params x p q) (hv : Roots x p q v) (hk : k ∈ box x q 0 d) :
    |radius p (k+v d) - radius q k| ≤ x^200 * radius q k := by
  have hx := h.pos
  have h₀ := leg h hv d k
  have h₁ := leg h hv (!d) (Q-q-k)
  rw [←hv.complement,show Q-q-k-center q (!d) = -(k-center q d) by
    rw [←center_other];abel,norm_neg] at h₁
  refine (length_diff _ _ _ _).trans ((add_le_add h₀ h₁).trans ?_)
  rw [←add_mul,←two_mul]
  refine (mul_le_mul_of_nonneg_left (local_bound h.toSmall h.mem h.lower d
    (base_mem.mp hk)) (by positivity)).trans ?_
  rw [show 2*(6*x^300)*(4*radius q k/x) = (48*x^299)*radius q k by field_simp;ring]
  exact mul_le_mul_of_nonneg_right (h.drop (by decide)) (radius_nonneg _ _)

theorem square_bound (h : Small x) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (he : |r-t| ≤ x^200*t) : |r^2-t^2| ≤ x^100 * t^2 := by
  have hn := h.pos
  have hu := mul_le_of_le_one_left ht (h.cap 200)
  have hv := le_of_abs_le he
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg hr ht)]
  refine (mul_le_mul (show r+t ≤ 3*t by linarith) he (abs_nonneg _) (by positivity)).trans ?_
  rw [show 3*t*(x^200*t) = 3*x^200*t^2 by ring]
  exact mul_le_mul_of_nonneg_right (h.drop (by decide)) (sq_nonneg _)

theorem translated (h : Params x p q) (hv : Roots x p q v) (hk : k ∈ box x q 0 d) :
    |h₂ (Q-p) (k+v d) - h₂ (Q-q) k| ≤ x^100 * h₂ (Q-q) k := by
  simpa only [radius_sq,h₂] using square_bound h.toSmall
    (radius_nonneg _ _) (radius_nonneg _ _) (radial h hv hk)

end Drift
end Moat
