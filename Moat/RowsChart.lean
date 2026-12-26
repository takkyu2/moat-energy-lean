module

public import Moat.LZChange

/-! # Tonelli and Fubini for the d-dependent terms on the full chart
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour MeasureTheory

namespace LZ

local notation "𝕍" => MeasureTheory.volume

/-- Positive integrands in the chart have an ordinary integral equal to
the iterated integral if both one-dimensional tests hold. -/
def onChart (F : Momentum → ℝ → ℝ) (e : Arc) (x : ℝ × ℝ) :=
  Contour.density x.1 * F (arc e x.1) x.2

theorem onChart_finite {F : Momentum → ℝ → ℝ} (e : Arc)
    (hm : Measurable (onChart F e))
    (ht : ∀ q : Momentum, 0 < cost q → Integrable (F q) ∧ ∀ t, 0 ≤ F q t)
    (ho : ArcIntegrable (fun q => ∫ t, F q t)) :
    Integrable (onChart F e) chartMeasure ∧
    (∫ x, onChart F e x ∂chartMeasure) =
      ∫ z in Set.Ioo (0:ℝ) 1, Contour.density z * ∫ t, F (arc e z) t := by
  have hi : Integrable (onChart F e) chartMeasure := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      exact (ht _ (cost_inside e z hz)).1.const_mul (Contour.density z)
    · refine (ho e).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      have hp (t : ℝ) : 0 ≤ Contour.density z * F (arc e z) t :=
        mul_nonneg (density_pos hz).le ((ht _ (cost_inside e z hz)).2 t)
      simp only [onChart,Real.norm_eq_abs,abs_of_nonneg (hp _),integral_const_mul]
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  simp only [onChart,integral_const_mul]

def pointK (D q : Momentum) (t : ℝ) := 1 / a₁ D q t
def pointN (D q : Momentum) (t : ℝ) := Zsum D q t / a₁ D q t

def chartK (e : Arc) (D : Momentum) := onChart (pointK D) e
def chartN (e : Arc) (D : Momentum) := onChart (pointN D) e

theorem chartK_measurable (e : Arc) : Measurable (Function.uncurry (chartK e)) := by
  have hd := density_measurable
  have ha := (continuous_arc e).measurable
  unfold Function.uncurry chartK onChart pointK a₁ a₀ moved shift grad cost J
  fun_prop

theorem chartN_measurable (e : Arc) : Measurable (Function.uncurry (chartN e)) := by
  have hd := density_measurable
  have ha := (continuous_arc e).measurable
  unfold Function.uncurry chartN onChart pointN a₁ a₀ Zsum Z radial moved shift grad cost J
  fun_prop

theorem chartK_test (e : Arc) (D : Momentum) :
    Integrable (chartK e D) chartMeasure ∧
    (∫ x, chartK e D x ∂chartMeasure) =
      ∫ z in Set.Ioo (0:ℝ) 1, Contour.density z * kRow D (arc e z) := by
  refine onChart_finite (F := pointK D) e ?_ ?_ (kRow_integrable D)
  · have h := (chartK_measurable e).comp (measurable_const (a := D) |>.prodMk
      (measurable_id (α := ℝ × ℝ)))
    exact h
  · exact fun q hc => ⟨k_integrable D hc,fun t => (one_div_pos.mpr (a₁_pos D hc t)).le⟩

theorem chartN_test (e : Arc) (D : Momentum) :
    Integrable (chartN e D) chartMeasure ∧
    (∫ x, chartN e D x ∂chartMeasure) =
      ∫ z in Set.Ioo (0:ℝ) 1, Contour.density z * nRow D (arc e z) := by
  refine onChart_finite (F := pointN D) e ?_ ?_ (nRow_integrable D)
  · have h := (chartN_measurable e).comp (measurable_const (a := D) |>.prodMk
      (measurable_id (α := ℝ × ℝ)))
    exact h
  · exact fun q hc => ⟨n_integrable D hc,fun t => (div_pos (Zsum_pos D hc t) (a₁_pos D hc t)).le⟩

theorem K_as_sum (D : Momentum) :
    ∑ e, ∫ x, chartK e D x ∂chartMeasure = K D :=
  sum_congr rfl fun e _ => (chartK_test e D).2

theorem N_as_sum (D : Momentum) :
    ∑ e, ∫ x, chartN e D x ∂chartMeasure = N D :=
  sum_congr rfl fun e _ => (chartN_test e D).2

theorem chart_inside : ∀ᵐ x ∂chartMeasure, x.1 ∈ Set.Ioo (0:ℝ) 1 := by
  apply (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioo)).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  exact Eventually.of_forall fun _ => hz

theorem chartK_nonneg (e : Arc) (D : Momentum) : 0 ≤ᵐ[chartMeasure] chartK e D := by
  filter_upwards [chart_inside] with x hx
  exact mul_nonneg (density_pos hx).le (one_div_pos.mpr (a₁_pos D (cost_inside e x.1 hx) x.2)).le

theorem chartN_nonneg (e : Arc) (D : Momentum) : 0 ≤ᵐ[chartMeasure] chartN e D := by
  filter_upwards [chart_inside] with x hx
  have hc := cost_inside e x.1 hx
  exact mul_nonneg (density_pos hx).le (div_pos (Zsum_pos D hc x.2) (a₁_pos D hc x.2)).le

theorem K_one (e : Arc) (D : Momentum) :
    (∫ x, ‖chartK e D x‖ ∂chartMeasure) ≤ K D := by
  rw [←K_as_sum]
  refine le_trans (le_of_eq (integral_congr_ae ?_))
    (single_le_sum (fun i _ => integral_nonneg_of_ae (chartK_nonneg i D)) (mem_univ e))
  filter_upwards [chartK_nonneg e D] with x hx
  exact (Real.norm_eq_abs _).trans (abs_of_nonneg hx)

theorem N_one (e : Arc) (D : Momentum) :
    (∫ x, ‖chartN e D x‖ ∂chartMeasure) ≤ N D := by
  rw [←N_as_sum]
  refine le_trans (le_of_eq (integral_congr_ae ?_))
    (single_le_sum (fun i _ => integral_nonneg_of_ae (chartN_nonneg i D)) (mem_univ e))
  filter_upwards [chartN_nonneg e D] with x hx
  exact (Real.norm_eq_abs _).trans (abs_of_nonneg hx)

end LZ
end Moat
