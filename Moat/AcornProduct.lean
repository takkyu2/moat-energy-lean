module

public import Moat.JadeCeiling

/-! # A scalar test for excluding energies below the candidate correction
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Acorn
open Moat.Dilute
variable {a ξ x y t w K A B I c d m n p v u : ℝ}
local notation "𝑰" => Contour.phaseI
set_option exponentiation.threshold 6000

theorem product {Z : ℝ}
    (hn : 0 < n) (hw : 0 < w) (hv : 0 < v) (hu : u < 1/2)
    (h : n*v/2 ≤ √p*√c+u*(n*v))
    (hc : c ≤ n^2*w*Z*v) :
    (1/2-u)^2 ≤ (p*w/v)*Z := by
  have hb : 0 < (1/2-u)*(n*v) := mul_pos (sub_pos.mpr hu) (by positivity)
  have hm : (1/2-u)*(n*v) ≤ √p*√c := by linarith only [h]
  have hp : 0 < p := Real.sqrt_pos.mp
    (pos_of_mul_pos_left (hb.trans_le hm) (sqrt_nonneg _))
  have hd : 0 < c := Real.sqrt_pos.mp
    (pos_of_mul_pos_right (hb.trans_le hm) (sqrt_nonneg _))
  have he := pow_le_pow_left₀ hb.le hm 2
  rw [mul_pow,mul_pow (√p),sq_sqrt hp.le,sq_sqrt hd.le] at he
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (n*v)^2)
  refine (he.trans (mul_le_mul_of_nonneg_left hc hp.le)).trans_eq ?_
  field_simp

theorem volume_factor (hw : 0 < w) (hv : 0 < v) (hy : 0 < y)
    (he : n = w^2*y^2) :
    (p/w*(m*v)+d/w*v+c*(B*(w/n*v)))*w/v =
      p*m+d+c*(B*(1/y^2)) := by
  rw [he];field_simp

end Acorn
end Moat
