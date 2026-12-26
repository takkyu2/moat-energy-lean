module

public import Moat.LZLog
public import Moat.LZSecond

/-! # A uniform normal integral estimate for the logarithmic finite part
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour MeasureTheory

namespace LZ

local notation "𝕍" => MeasureTheory.volume

def firstBound (q : Momentum) (t : ℝ) :=
  (Z q t)^2 * |R q| + majorLog q t / (π * J q)

variable {q : Momentum}

theorem first_estimate (hj : 0 < J q) (t : ℝ) : ‖first q t‖ ≤ firstBound q t := by
  have hc := hj.trans_le (J_le_cost q)
  rw [first,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (sq_nonneg _)).trans ?_
  rw [mul_add,abs_div,abs_of_pos (mul_pos pi_pos hj),←mul_div_assoc]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (majorLog_bound hc t) (by positivity))

theorem firstBound_integral (hj : 0 < J q) : Integrable (firstBound q) ∧
    (∫ t, firstBound q t) =
    (√(4*π) / √(J q)) * (π/2 * (J q * |R q|) + |log √(cost q)| / 2 + logMoment/π) := by
  have hc := hj.trans_le (J_le_cost q)
  have h₁ := (radial_sq_integrable hc).mul_const |R q|
  have h₂ := (majorLog_finite hc).1.div_const (π * J q)
  refine ⟨h₁.add h₂,?_⟩
  unfold firstBound Z
  rw [integral_add h₁ h₂,integral_mul_const,radial_sq_integral hc,
    integral_div,(majorLog_finite hc).2]
  have he : √(cost q) = √(4*π) * √(J q) := sqrt_mul (by positivity) _
  rw [he]
  have hr := sqrt_pos.mpr hj
  field_simp
  ring_nf
  rw [sq_sqrt hj.le]
  ring

theorem low_log (hj : 0 < J q) : |log (J q)| * √(√(J q)) ≤ 4 := by
  have ht := sqrt_pos.mpr (sqrt_pos.mpr hj)
  have h := log_le_self (inv_nonneg.mpr ht.le)
  rw [log_inv,log_sqrt (sqrt_nonneg _),log_sqrt hj.le] at h
  rw [abs_of_nonpos (log_nonpos hj.le (J_le q)),← le_div_iff₀ ht,div_eq_mul_inv]
  linarith

theorem firstBound_le (hj : 0 < J q) {C : ℝ} (hC : 0 ≤ C)
    (h : |R q| ≤ C * (1 + |log (J q)|) / J q) :
    (∫ t, firstBound q t) ≤ (√(4*π)*(π/2 * (5*C) + 3 + logMoment/π)) * (tilt q)⁻¹ := by
  have ht := sqrt_pos.mpr (sqrt_pos.mpr hj)
  have hh := sqrt_le_one.mpr (sqrt_le_one.mpr (J_le q))
  have h₁ : (J q * |R q|) * √(√(J q)) ≤ 5*C := by
    have hb := (le_div_iff₀ hj).mp h
    have hu := mul_le_mul_of_nonneg_right hb ht.le
    nlinarith [mul_le_mul_of_nonneg_right (low_log hj) hC,mul_le_mul_of_nonneg_right hh hC]
  have h₂ := logroot_bound hj
  have h₃ := mul_le_of_le_one_right (div_nonneg logMoment_nonneg pi_pos.le) hh
  rw [(firstBound_integral hj).2,←div_eq_mul_inv,le_div_iff₀ (tilt_pos hj),tilt]
  rw [mul_right_comm _ _ (√(J q) * √(√(J q))),←mul_assoc _ (√(J q)),
    div_mul_cancel₀ _ (sqrt_pos.mpr hj).ne',mul_assoc,mul_comm (√(√(J q)))]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  linarith [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ π/2)]

def finiteMajor (e : Arc) (x : ℝ × ℝ) :=
  Contour.density x.1 * firstBound (arc e x.1) x.2

theorem first_ae (h : Spec.LZ1) (e : Arc) :
    AEStronglyMeasurable (firstChart e) chartMeasure ∧
    AEStronglyMeasurable (finiteMajor e) chartMeasure := by
  let r : ℝ → ℝ := fun z => if z ∈ Set.Ioo (0:ℝ) 1 then R (arc e z) else 0
  have hr : Measurable r := R_arc_measurable h e
  have ha := (continuous_arc e).measurable
  have hd := density_measurable
  constructor
  · have hm : Measurable (fun x : ℝ × ℝ => Contour.density x.1 * ((Z (arc e x.1) x.2)^2 *
        (r x.1 - log |x.2| / (π*J (arc e x.1))))) := by
      unfold Z radial cost J
      fun_prop
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [chart_inside] with x hx
    simp only [firstChart,first,r,hx,ite_true]
  · have hm : Measurable (fun x : ℝ × ℝ => Contour.density x.1 *
        ((Z (arc e x.1) x.2)^2 * |r x.1| + majorLog (arc e x.1) x.2 / (π*J (arc e x.1)))) := by
      unfold majorLog Z radial logProfile lorentz cost J
      fun_prop
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [chart_inside] with x hx
    simp only [finiteMajor,firstBound,r,hx,ite_true]

theorem finiteMajor_integrable (h : Spec.LZ1) {C : ℝ} (hC : 0 ≤ C)
    (hr : ∀ q ∈ curve, 0 < J q → |R q| ≤ C * (1 + |log (J q)|) / J q) (e : Arc) :
    Integrable (finiteMajor e) chartMeasure := by
  apply (integrable_prod_iff (first_ae h e).2).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact (firstBound_integral (J_inside e z hz)).1.const_mul (Contour.density z)
  · let c := √(4*π)*(π/2 * (5*C) + 3 + logMoment/π)
    have hmeas := (first_ae h e).2.norm
    refine Integrable.mono' ((tilt_integrable.const_mul c) e) ?_ ?_
    · exact hmeas.integral_prod_right'
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have hp := density_pos hz
    have hj := J_inside e z hz
    have hn (t : ℝ) : 0 ≤ firstBound (arc e z) t :=
      (norm_nonneg _).trans (first_estimate hj t)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [finiteMajor,Real.norm_of_nonneg (mul_nonneg hp.le (hn _)),integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (firstBound_le hj hC (hr _ (arc_mem e (Set.Ioo_subset_Icc_self hz)) hj)) hp.le

theorem first_of_finitePart (h : Spec.LZ1) {C : ℝ} (hC : 0 ≤ C)
    (hr : ∀ q ∈ curve, 0 < J q → |R q| ≤ C * (1 + |log (J q)|) / J q) (e : Arc) :
    Integrable (firstChart e) chartMeasure := by
  apply (finiteMajor_integrable h hC hr e).mono' (first_ae h e).1
  filter_upwards [chart_inside] with x hx
  rw [firstChart,norm_mul,Real.norm_of_nonneg (density_pos hx).le]
  exact mul_le_mul_of_nonneg_left (first_estimate (J_inside e x.1 hx) _) (density_pos hx).le

end LZ
end Moat
