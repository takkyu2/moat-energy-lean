module

public import Moat.Fiber

/-! # Integrated-weight majorant for the radial response
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Mica

open Moat.Fiber
variable {H ρ η α B a b x y u v z : ℝ} {m n : ℕ}


open Moat.Contour

theorem product_bound {c t : ℝ} (hc : 0 < c) (hc' : c ≤ 16) (ht : |t| ≤ B)
    (hη : 0 ≤ η) (hη' : η*(1+B)^2 ≤ 1) :
    (1+|t|)^2 * Fiber.major true η c t ≤ 33/(t^2+c) := by
  have hd : 0 < t^2+c := by positivity
  have he : η*(1+|t|)^2 ≤ 1 := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ht) 2) hη).trans hη'
  have hh : (1+|t|)^2*c ≤ 32*(t^2+c) := by
    have hv := sq_nonneg (|t|-1)
    rw [sub_sq,sq_abs] at hv
    rw [add_sq,sq_abs]
    linarith only [mul_nonneg hv hc.le,mul_le_mul_of_nonneg_right hc' (sq_nonneg t),hc]
  have hp : Fiber.part true c t = c/(t^2+c)^2 := by
    simp only [Fiber.part,ite_true,radial]
    field_simp
  rw [Fiber.major,hp]
  field_simp
  linarith only [hh,mul_le_mul_of_nonneg_right he hd.le]

theorem denominator {c t x y : ℝ} (hx : 0 < x) (hc : x ≤ c)
    (hy : y^2 ≤ t^2+x) : 33/(t^2+c) ≤ 66/(x+y^2) := by
  rw [div_le_div_iff₀ (by linarith only [hx,hc,sq_nonneg t]) (by positivity)]
  linarith only [hc,hy,sq_nonneg t]

end Mica
end Moat
