module

public import Moat.SeaweedBill
public import Moat.SpruceResult

/-! # Normalizing the dual contact loss in units of the subleading energy
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Quince
open Moat.Dilute
variable {b e k ξ H y v w n t z E m p A B K u Z : ℝ}
local notation "𝑰" => Contour.phaseI
local notation "𝙘" => (Contour.contactD*Contour.phaseI^2)
local notation "𝒆" => (y^(-8:ℤ))
local notation "𝒓" => (1+𝒆)
local notation "𝜀" => (32*𝒆+y^(-4:ℤ))
set_option exponentiation.threshold 6000
set_option maxHeartbeats 1200000

def error (ξ e k z : ℝ) := 2*(k*|z|+ξ+34*4^12*k)+2*e

def cost (b ξ e k z : ℝ) :=
  (√(Spruce.price (1+e) e ξ) + √(2*e*error ξ e k z + 18*k*z) + √(error ξ e k z))^2/b

theorem split (he : 0 ≤ e) (hH : 0 ≤ H) (b ξ y z m : ℝ) :
    Seaweed.surcharge (1+e) (Spruce.price (1+e) e ξ*H) (m*H) (y^2*z*H) / b =
      (√(Spruce.price (1+e) e ξ)+√(2*e*m+18*(e*y^2)*z)+√m)^2/b*H := by
  unfold Seaweed.surcharge
  rw [add_sub_cancel_left,←Real.sqrt_mul he,
    show e*(2*(m*H)+18*(y^2*z*H)) = (2*e*m+18*(e*y^2)*z)*H by ring,
    Real.sqrt_mul' _ hH,Real.sqrt_mul' (2*e*m+18*(e*y^2)*z) hH,Real.sqrt_mul' m hH,
    ←add_mul,←add_mul,mul_pow,Real.sq_sqrt hH]
  ring

theorem scale (hb : 0 < b) (he : 0 ≤ e) (hH : 0 ≤ H)
    (ht : t^2 ≤ e) (hE : E = y^2*z*H) (ξ : ℝ) :
    Seaweed.mark (1+e) b (Spruce.price (1+e) e ξ*H) (e*H) t (ξ*H) (e*y^2*H) E ≤
      E+cost b ξ e (e*y^2) z*H := by
  have hh : t^2*E ≤ e*(y^2*|z| * H) := by
    rw [hE]
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)) hH)
      (sq_nonneg _)) ?_
    exact mul_le_mul_of_nonneg_right ht (by positivity)
  have h : 2*(t^2*E+ξ*H+34*4^12*(e*y^2*H))+2*(e*H) ≤ error ξ e (e*y^2) z*H := by
    unfold error
    linarith only [hh]
  unfold Seaweed.mark cost
  refine (Seaweed.mono hb le_rfl h le_rfl).trans_eq ?_
  unfold Seaweed.amount
  rw [hE,split he hH]

end Quince
end Moat
