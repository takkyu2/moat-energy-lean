module

public import Moat.LZSecond

/-! # An integrable majorant for the optimized transfer to four legs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace LZ

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume

def penalty (D q : Momentum) (t : ℝ) := cost q / (a₀ D q t * a₁ D q t)

def penaltyChart (e : Arc) (x : Momentum × ℝ × ℝ) :=
  Contour.density x.2.1 * penalty x.1 (arc e x.2.1) x.2.2

theorem penaltyChart_measurable (e : Arc) : Measurable (penaltyChart e) := by
  have ha := (continuous_arc e).measurable
  have hd := density_measurable
  unfold penaltyChart penalty a₁ a₀ moved shift grad cost J
  fun_prop

variable {q : Momentum}

theorem penalty_scale (hc : 0 < cost q) (x : Triple) :
    penalty x.1 q x.2 = diagonal (normalized q x) / cost q := by
  have h₀ := normalized_denom hc x
  have h₁ : denom (normalized q x) + 2 = a₁ x.1 q x.2 / cost q := by
    rw [h₀,a₁,add_div,mul_div_cancel_right₀ _ hc.ne']
  rw [diagonal,h₁,h₀,penalty,div_mul_div_comm,div_div_eq_mul_div]
  field_simp

theorem penalty_integral (h : 0 < J q) :
    Integrable (fun x : Triple => penalty x.1 q x.2) ∧
    (∫ x : Triple, ‖penalty x.1 q x.2‖) =
      (4 * π * (√(cost q))⁻¹) * ∫ y, ‖diagonal y‖ := by
  have hc : 0 < cost q := mul_pos (by positivity) h
  have he := scales_normalized h
  have ha : 0 ≤ 1 / J q * (√(cost q)^3) := by positivity
  simp_rw [penalty_scale hc]
  refine ⟨(he.integrable_comp_of_integrable
    (diagonal_integrable.smul_measure ENNReal.ofReal_ne_top)).div_const _,?_⟩
  simp_rw [norm_div,Real.norm_eq_abs (cost q),abs_of_pos hc,integral_div]
  have hh := (scales_integral ha he diagonal_integrable.norm).2
  rw [hh]
  have hp := sqrt_pos.mpr hc
  field_simp
  rw [show √(cost q)^4 = (cost q)^2 by
    rw [show ∀ a : ℝ, a^4 = (a^2)^2 by intro a; ring,sq_sqrt hc.le]]
  unfold cost
  ring

theorem penaltyChart_integrable (e : Arc) : Integrable (penaltyChart e) fullMeasure := by
  rw [←move_first.integrable_comp (penaltyChart_measurable e).aestronglyMeasurable]
  apply (integrable_prod_iff (((penaltyChart_measurable e).comp
    move_first.measurable).aestronglyMeasurable)).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have hj := J_pos e (Set.Ioo_subset_Ioc_self hz)
    exact (penalty_integral hj).1.const_mul (Contour.density z)
  · refine ((invroot_integrable e).const_mul (4*π * ∫ y, ‖diagonal y‖)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have hj := J_pos e (Set.Ioo_subset_Ioc_self hz)
    simp only [Function.comp_apply,penaltyChart,norm_mul,Real.norm_eq_abs (Contour.density z),
      abs_of_pos (density_pos hz),integral_const_mul,(penalty_integral hj).2]
    ring

end LZ
end Moat
