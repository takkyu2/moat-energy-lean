module

public import Moat.AxisIntegral
public import Moat.RowsChart

/-! # Absolute convergence of the second integral of (LZ3) and its minimization
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour MeasureTheory

namespace LZ

local notation "𝕍" => MeasureTheory.volume

theorem chart_multiplier {f : Momentum → ℝ × ℝ → ℝ} {m : Momentum → ℝ}
    (hm : Measurable m) (hf : Measurable (Function.uncurry f))
    (hi : ∀ D, Integrable (f D) chartMeasure)
    (bound : ∀ D, |m D| * (∫ x, ‖f D x‖ ∂chartMeasure) ≤ saving D) :
    Integrable (fun x : Momentum × ℝ × ℝ => m x.1 * f x.1 x.2) fullMeasure := by
  have hmeas := ((hm.comp (measurable_fst (β := ℝ × ℝ))).mul hf)
  apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall (fun D => (hi D).const_mul (m D)),?_⟩
  refine saving_integrable.mono' ?_ ?_
  · exact (StronglyMeasurable.integral_prod_right
      (f := fun D x => ‖m D * f D x‖) hmeas.stronglyMeasurable.norm).aestronglyMeasurable
  filter_upwards with D
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  change (∫ x, ‖m D * f D x‖ ∂chartMeasure) ≤ saving D
  simp only [norm_mul,Real.norm_eq_abs (m D),integral_const_mul]
  exact bound D

theorem dN (D : Momentum) : |dStar D| * N D = saving D := by
  rw [abs_of_nonpos (dStar_bounds D).2,dStar,←neg_div,neg_neg,saving]
  ring

theorem dK (D : Momentum) : dStar D ^ 2 * K D = saving D := by
  have := K_pos D
  unfold dStar saving
  field_simp

theorem linear_integrable (e : Arc) :
    Integrable (fun x : Momentum × ℝ × ℝ => dStar x.1 * chartN e x.1 x.2) fullMeasure := by
  refine chart_multiplier dStar_measurable (chartN_measurable e) (fun D => (chartN_test e D).1)
    (fun D => ?_)
  rw [←dN]
  exact mul_le_mul_of_nonneg_left (N_one e D) (abs_nonneg _)

theorem quadratic_integrable (e : Arc) :
    Integrable (fun x : Momentum × ℝ × ℝ => dStar x.1 ^ 2 * chartK e x.1 x.2) fullMeasure := by
  refine chart_multiplier (m := fun D => dStar D ^ 2) (dStar_measurable.pow_const 2)
    (chartK_measurable e) (fun D => (chartK_test e D).1) (fun D => ?_)
  rw [←dK,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (K_one e D) (sq_nonneg _)

def trialChart (d : Momentum → ℝ) (e : Arc) (x : Momentum × ℝ × ℝ) :=
  Contour.density x.2.1 * difference x.1 (arc e x.2.1) x.2.2 (d x.1)

theorem expand_trial (d : Momentum → ℝ) (e : Arc) (x : Momentum × ℝ × ℝ) :
    trialChart d e x = bareChart e x + 2 * (d x.1 * chartN e x.1 x.2) +
      d x.1 ^ 2 * chartK e x.1 x.2 := by
  unfold trialChart bareChart difference chartN chartK onChart pointN pointK
  ring

theorem second_integrable (e : Arc) : Integrable (secondChart e) fullMeasure := by
  exact (((bareChart_integrable e).add ((linear_integrable e).const_mul 2)).add
    (quadratic_integrable e)).congr (Eventually.of_forall fun x => (expand_trial dStar e x).symm)

/-- The response correction is integrable at fixed D regardless of the
integrability of the d=0 term in each exceptional slice. -/
theorem variation_chart (d : Momentum → ℝ) (D : Momentum) (e : Arc) :
    (∫ x, (trialChart d e (D,x) - secondChart e (D,x)) ∂chartMeasure) =
      2 * (d D - dStar D) * (∫ x, chartN e D x ∂chartMeasure) +
      ((d D)^2 - (dStar D)^2) * (∫ x, chartK e D x ∂chartMeasure) := by
  have he (x : ℝ × ℝ) :
      trialChart d e (D,x) - secondChart e (D,x) =
      2 * (d D - dStar D) * chartN e D x +
        ((d D)^2 - (dStar D)^2) * chartK e D x := by
    change trialChart d e (D,x) - trialChart dStar e (D,x) = _
    rw [expand_trial,expand_trial]
    dsimp
    ring
  simp_rw [he]
  rw [integral_add ((chartN_test e D).1.const_mul _) ((chartK_test e D).1.const_mul _),
    integral_const_mul,integral_const_mul]

theorem variation_row (d : Momentum → ℝ) (D : Momentum) :
    (∑ e, ∫ x, (trialChart d e (D,x) - secondChart e (D,x)) ∂chartMeasure) =
      K D * (d D - dStar D)^2 := by
  simp_rw [variation_chart]
  rw [sum_add_distrib,←mul_sum,←mul_sum,N_as_sum,K_as_sum]
  have h : K D * dStar D = -N D := mul_div_cancel₀ _ (K_pos D).ne'
  linear_combination 2 * (d D - dStar D) * h

def costFunctional (d : Momentum → ℝ) :=
  (∑ e, ∫ x, trialChart d e x ∂fullMeasure) / (2*(2*π)^2)

theorem gap_integrable {d : Momentum → ℝ}
    (hd : ∀ e, Integrable (trialChart d e) fullMeasure) :
    Integrable (fun D => K D * (d D - dStar D)^2) := by
  simp_rw [←variation_row d]
  exact integrable_finsetSum univ
    (fun e _ => ((hd e).sub (second_integrable e)).integral_prod_left)

/-- No extra decay assumption on d is needed here. -/
theorem gap {d : Momentum → ℝ} (hd : ∀ e, Integrable (trialChart d e) fullMeasure) :
    costFunctional d - B₂ = (∫ D, K D * (d D - dStar D)^2) / (2*(2*π)^2) := by
  rw [costFunctional,B₂,←sub_div,←sum_sub_distrib]
  simp_rw [←variation_row d]
  rw [integral_finsetSum univ (f := fun e D => ∫ x,
    (trialChart d e (D,x) - secondChart e (D,x)) ∂chartMeasure)
    (fun e _ => ((hd e).sub (second_integrable e)).integral_prod_left)]
  congr 1
  apply sum_congr rfl
  intro e _
  rw [←integral_sub (hd e) (second_integrable e)]
  exact integral_prod _ ((hd e).sub (second_integrable e))

theorem minimum {d : Momentum → ℝ} (hd : ∀ e, Integrable (trialChart d e) fullMeasure) :
    costFunctional dStar = B₂ ∧ B₂ ≤ costFunctional d := by
  refine ⟨rfl,sub_nonneg.mp ?_⟩
  rw [gap hd]
  exact div_nonneg (integral_nonneg fun D => mul_nonneg (K_pos D).le (sq_nonneg _)) (by positivity)

theorem second_value :
    B₂ = ((∑ e, ∫ x, bareChart e x ∂fullMeasure) - ∫ D, saving D) / (2*(2*π)^2) := by
  have he := gap (d := fun _ => 0) bareChart_integrable
  have hh (D : Momentum) : K D * (0 - dStar D)^2 = saving D := by
    rw [zero_sub,neg_sq,mul_comm,dK]
  simp_rw [hh] at he
  rw [sub_div]
  change _ = costFunctional (fun _ => 0) - _
  linarith

end LZ
end Moat
