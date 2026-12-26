module

public import Moat.RibbonArea

/-! # Integrable normal sampling, including absolute values
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Ribbon

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber

def point (e : Arc) (w : ℝ) (u : ℝ × ℝ) : Momentum :=
  (chart e u.1,ordinate e.2.2 (chart e u.1) w u.2)

def live (e : Arc) (w : ℝ) := {u : ℝ × ℝ | valid (chart e u.1) w u.2}

def sample (e : Arc) (w : ℝ) (F : Momentum → ℝ) (u : ℝ × ℝ) :=
  Contour.density u.1 * J (arc e u.1) * vertical F e.2.2 (chart e u.1) w u.2

theorem sample_eq (e : Arc) (w : ℝ) (F : Momentum → ℝ) (u : ℝ × ℝ) :
    sample e w F u = if u ∈ live e w then
      Contour.density u.1 * (J (arc e u.1)/J (point e w u)) * F (point e w u) else 0 := by
  unfold sample vertical live point
  simp only [Set.mem_ofPred_eq,J]
  split <;> ring

theorem point_cont (e : Arc) (w : ℝ) : Continuous (point e w) := by
  have hc : Continuous (chart e) := (continuous_arc e).fst
  unfold point ordinate arg
  fun_prop

theorem live_meas (e : Arc) (w : ℝ) : MeasurableSet (live e w) := by
  have hc : Continuous (chart e) := (continuous_arc e).fst
  have hh : Continuous (fun u : ℝ × ℝ => arg (chart e u.1) w u.2) := by
    unfold arg; fun_prop
  exact hh.measurable measurableSet_Ioo

theorem measurable_sample (e : Arc) (w : ℝ) (hm : Measurable F) : Measurable (sample e w F) := by
  have hd := density_measurable
  have hc := (continuous_arc e).measurable
  have hp := (point_cont e w).measurable
  simp_rw [show sample e w F = fun u => if u ∈ live e w then
      Contour.density u.1 * (J (arc e u.1)/J (point e w u)) * F (point e w u) else 0
    from funext (sample_eq _ _ _)]
  refine Measurable.ite (live_meas e w) ?_ measurable_const
  unfold J
  fun_prop

theorem sample_norm (e : Arc) (w : ℝ) (F : Momentum → ℝ) (hz : z ∈ Set.Ioo (0:ℝ) 1) (t : ℝ) :
    ‖sample e w F (z,t)‖ = sample e w (fun k => ‖F k‖) (z,t) := by
  simp only [sample_eq]
  split
  · have hh : 0 ≤ Contour.density z * (J (arc e z) / J (point e w (z,t))) :=
      mul_nonneg (density_pos hz).le (div_nonneg (abs_nonneg _) (abs_nonneg _))
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg hh]
  exact norm_zero

theorem slice_value (h : Regular F) (e : Arc) (hw : 0 < w) (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    (∫ t, sample e w F (z,t)) =
      (|(tangent e z).1| • slice F e.2.2 (chart e z)) / (w*(2*π)^2) := by
  simp only [sample,integral_const_mul,
    (vertical_exact e.2.2 hw (chart e z) (h.on_side e.2.2 _)).2,
    smul_eq_mul,Tube.horizontal_area e hz]
  field_simp

theorem horizontal_exact (h : Regular F) (e : Arc) :
    IntegrableOn (fun z => |(tangent e z).1| • slice F e.2.2 (chart e z)) (Set.Ioo (0:ℝ) 1) ∧
    (∫ x in span e, slice F e.2.2 x) =
      ∫ z in Set.Ioo (0:ℝ) 1, |(tangent e z).1| • slice F e.2.2 (chart e z) := by
  have hd (z : ℝ) (hz : z ∈ Set.Ioo (0:ℝ) 1) :
      HasDerivWithinAt (chart e) (tangent e z).1 (Set.Ioo 0 1) z :=
    (tangent_deriv e hz).1.hasDerivWithinAt
  exact ⟨(integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioo hd (injection e) _).mp ((h.slices e.2.2).mono_set (span_range e)),
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd (injection e) _⟩

theorem sample_integrable (h : Regular F) (e : Arc) (hw : 0 < w) :
    Integrable (sample e w F) chartMeasure := by
  apply (integrable_prod_iff (measurable_sample e w h.meas).aestronglyMeasurable).mpr
  constructor
  · exact Eventually.of_forall fun z =>
      (vertical_exact e.2.2 hw (chart e z) (h.on_side e.2.2 _)).1.const_mul
        (Contour.density z * J (arc e z))
  refine ((horizontal_exact h.norm e).1.div_const (w*(2*π)^2)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  simp only [sample_norm e w F hz,slice_value h.norm e hw hz]

theorem sum_formula (h : Regular F) (hw : 0 < w)
    (ho : ∀ k ∈ zone, F k ≠ 0 → cos k.1 ∈ Set.Ioo (0:ℝ) 1) :
    (∫ k in zone, F k)/(w*(2*π)^2) =
      ∑ e : Arc, ∫ u, sample e w F u ∂chartMeasure := by
  rw [partition h ho,Finset.sum_div]
  refine sum_congr rfl fun e _ => ?_
  rw [integral_prod _ (sample_integrable h e hw),(horizontal_exact h e).2,←integral_div]
  exact setIntegral_congr_fun measurableSet_Ioo fun z hz => (slice_value h e hw hz).symm

end Ribbon
end Moat
