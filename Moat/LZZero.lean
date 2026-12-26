module

public import Moat.LZBase

/-! # Absolute convergence of LZ3 at d=0, with all arc endpoints included
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour MeasureTheory

namespace LZ

local notation "𝕍" => MeasureTheory.volume

def bareChart (e : Arc) (x : Momentum × (ℝ × ℝ)) :=
  Contour.density x.2.1 * difference x.1 (arc e x.2.1) x.2.2 0

theorem bareChart_measurable (e : Arc) : Measurable (bareChart e) := by
  have ha := (continuous_arc e).measurable
  have hd := density_measurable
  unfold bareChart difference a₁ a₀ Zsum Z radial moved shift grad cost J
  fun_prop

variable {q : Momentum}

theorem normalized_Z (hc : 0 < cost q) (t : ℝ) :
    lorentz (t / √(cost q)) = Z q t := by
  rw [lorentz,div_pow,sq_sqrt hc.le,one_add_div hc.ne',inv_div,Z,radial,add_comm]

theorem normalized_denom (hc : 0 < cost q) (x : Triple) :
    denom (normalized q x) = a₀ x.1 q x.2 / cost q := by
  simp only [denom,normalized,div_pow,sq_sqrt hc.le,a₀,add_div]

theorem bare_scale (hc : 0 < cost q) (x : Triple) :
    difference x.1 q x.2 0 = bare (normalized q x) / cost q := by
  have h₀ := normalized_denom hc x
  have h₁ : denom (normalized q x) + 2 = a₁ x.1 q x.2 / cost q := by
    rw [h₀,a₁,add_div,mul_div_cancel_right₀ _ hc.ne']
  rw [bare,h₁,h₀]
  simp only [normalized,normalized_Z hc,difference,add_zero,Zsum,sub_div,div_div_eq_mul_div]
  field_simp

theorem zero_integral (h : 0 < J q) :
    Integrable (fun x : Triple => difference x.1 q x.2 0) ∧
    (∫ x : Triple, ‖difference x.1 q x.2 0‖) =
      (4 * π * (√(cost q))⁻¹) * ∫ y, ‖bare y‖ := by
  have hc : 0 < cost q := mul_pos (by positivity) h
  have he := scales_normalized h
  have ha : 0 ≤ 1 / J q * (√(cost q)^3) := by positivity
  simp_rw [bare_scale hc]
  refine ⟨(he.integrable_comp_of_integrable
    (bare_integrable.smul_measure ENNReal.ofReal_ne_top)).div_const _,?_⟩
  simp_rw [norm_div,Real.norm_eq_abs (cost q),abs_of_pos hc,integral_div]
  have hh := (scales_integral ha he bare_integrable.norm).2
  rw [hh]
  have hp := sqrt_pos.mpr hc
  field_simp
  rw [show √(cost q)^4 = (cost q)^2 by
    rw [show ∀ a : ℝ, a^4 = (a^2)^2 by intro a; ring,sq_sqrt hc.le]]
  unfold cost
  ring

theorem bareChart_integrable (e : Arc) : Integrable (bareChart e) fullMeasure := by
  rw [←move_first.integrable_comp (bareChart_measurable e).aestronglyMeasurable]
  apply (integrable_prod_iff (((bareChart_measurable e).comp
    move_first.measurable).aestronglyMeasurable)).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have hj := J_pos e (Set.Ioo_subset_Ioc_self hz)
    exact (zero_integral hj).1.const_mul (Contour.density z)
  · refine ((invroot_integrable e).const_mul (4*π * ∫ y, ‖bare y‖)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have hj := J_pos e (Set.Ioo_subset_Ioc_self hz)
    simp only [Function.comp_apply,bareChart,norm_mul,Real.norm_eq_abs (Contour.density z),
      abs_of_pos (density_pos hz),integral_const_mul,(zero_integral hj).2]
    ring

end LZ
end Moat
