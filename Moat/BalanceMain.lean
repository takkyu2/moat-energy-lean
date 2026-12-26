module

public import Moat.BalanceDelta

/-! # Recover the exact massive diagonal contribution to (MF2)
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Balance

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ
variable {a b t : ℝ} {q : Momentum}

theorem diff_integrable (e : Arc) :
    Integrable (fun x => firstChart e x - massChart e x) chartMeasure :=
  ((((loss_integrable e).integral_prod_right.const_mul 2).div_const ((2*π)^2))).congr
    (shift_at e).symm

theorem mass_integrable (e : Arc) : Integrable (massChart e) chartMeasure := by
  refine ((first_integrable e).sub (diff_integrable e)).congr (Eventually.of_forall ?_)
  intro x
  simp

theorem subtract (e : Arc) :
    (∫ x, firstChart e x ∂chartMeasure) - (∫ x, massChart e x ∂chartMeasure) =
      2 * (∫ x, loss e x ∂fullMeasure) / (2*π)^2 := by
  rw [←integral_sub (first_integrable e) (mass_integrable e),integral_congr_ae (shift_at e),
    integral_div,integral_const_mul,integral_prod_symm _ (loss_integrable e)]

def massive := (∑ e, ∫ x, massChart e x ∂chartMeasure) / 2
def adjustment := (∑ e, ∫ x, loss e x ∂fullMeasure) / (2*π)^2

theorem massive_eq : B₁ - massive = adjustment := by
  rw [B₁,massive,adjustment,←sub_div,←sum_sub_distrib]
  simp_rw [subtract]
  rw [←sum_div,←mul_sum]
  ring

end Balance
end Moat
