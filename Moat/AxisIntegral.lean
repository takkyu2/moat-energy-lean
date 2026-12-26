module

public import Moat.AxisDecay

/-! # A weighted contour estimate replacing the angular decomposition of LZ5
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour MeasureTheory

namespace LZ

local notation "𝕍" => MeasureTheory.volume

def weight (q : Momentum) := (tilt q)⁻¹
def major (D q : Momentum) := weight q * decay (axisMap q D)
def envelope (D : Momentum) := omega (major D)
def weightMass := omega weight

theorem wm_pos : 0 < weightMass := tilt_mass_pos

theorem weight_pos {q : Momentum} (h : 0 < J q) : 0 < weight q :=
  inv_pos.mpr (tilt_pos h)

theorem major_measurable : Measurable (Function.uncurry major) := by
  unfold Function.uncurry major weight tilt decay axisMap J
  fun_prop

theorem major_integrable (D : Momentum) : ArcIntegrable (major D) := by
  have hm : Measurable (major D) := by
    unfold major weight tilt decay axisMap J
    fun_prop
  apply tilt_integrable.dom hm
  intro e z hz
  have hp := weight_pos (J_inside e z hz)
  rw [major,abs_of_pos (mul_pos hp (decay_pos _))]
  exact mul_le_of_le_one_right hp.le (decay_le _)

theorem env_finite (e : Arc) :
    Integrable (fun x : Momentum × ℝ => Contour.density x.2 * major x.1 (arc e x.2))
      ((𝕍 : Measure Momentum).prod lineMeasure) := by
  have hm : Measurable (fun x : Momentum × ℝ => Contour.density x.2 * major x.1 (arc e x.2)) :=
    by
      have ha := (continuous_arc e).measurable
      have hd := density_measurable
      unfold major weight tilt decay axisMap J
      fun_prop
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have hp := axis_preserving (J_inside e z hz)
    exact ((hp.integrable_comp_of_integrable decay_integrable).const_mul
      (weight (arc e z))).const_mul (Contour.density z)
  · refine ((tilt_integrable e).mul_const (∫ y, decay y)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have hj := J_inside e z hz
    have hmap := axis_preserving hj
    have he : (∫ x, decay (axisMap (arc e z) x)) = ∫ y, decay y := by
      rw [←integral_map hmap.measurable.aemeasurable
        (by rw [hmap.map_eq]; exact decay_integrable.aestronglyMeasurable),hmap.map_eq]
    simp only [major,norm_mul,Real.norm_eq_abs,abs_of_pos (density_pos hz),
      abs_of_pos (inv_pos.mpr (tilt_pos hj)),abs_of_pos (decay_pos _),integral_const_mul,he,weight,mul_assoc]

theorem envelope_integrable : Integrable envelope :=
  integrable_finsetSum univ fun e _ => (env_finite e).integral_prod_left

theorem envelope_nonneg (D : Momentum) : 0 ≤ envelope D :=
  omega_nonneg (fun e z hz => (mul_pos (weight_pos (J_inside e z hz)) (decay_pos _)).le)

theorem row_dual (D : Momentum) (r : ℝ) {q : Momentum} (h : 0 < J q) :
    2*r*nRow D q ≤ r^2*weight q + 73728/(1+‖D‖)*major D q := by
  have ht := tilt_pos h
  have he : (tilt q * nRow D q)^2 ≤ 73728 / (1+‖D‖) * decay (axisMap q D) := by
    rw [mul_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith [nRow_decay h D]
  apply le_of_mul_le_mul_right _ ht
  rw [add_mul,major,weight,mul_assoc (r^2),inv_mul_cancel₀ ht.ne',mul_one,
    mul_assoc (73728 / (1+‖D‖)),mul_right_comm _ (decay _),inv_mul_cancel₀ ht.ne',one_mul]
  nlinarith [sq_nonneg (r-tilt q*nRow D q)]

theorem N_dual (D : Momentum) (r : ℝ) :
    2*r*N D ≤ r^2*weightMass + 73728/(1+‖D‖)*envelope D := by
  have hw : ArcIntegrable weight := tilt_integrable
  have he := omega_mono ((nRow_integrable D).const_mul (2*r))
    ((hw.const_mul (r^2)).add ((major_integrable D).const_mul (73728/(1+‖D‖))))
    (fun e z hz => row_dual D r (J_inside e z hz))
  rw [omega_add (hw.const_mul (r^2)) ((major_integrable D).const_mul _),
    omega_const_mul,omega_const_mul,omega_const_mul] at he
  exact he

theorem N_weighted (D : Momentum) :
    N D ^ 2 * (1+‖D‖) ≤ 73728 * weightMass * envelope D := by
  have hm := wm_pos
  have h := N_dual D (N D / weightMass)
  field_simp at h
  linarith

def saving (D : Momentum) := N D ^ 2 / K D

theorem saving_nonneg (D : Momentum) : 0 ≤ saving D :=
  div_nonneg (sq_nonneg _) (K_pos D).le

theorem saving_le (D : Momentum) :
    saving D ≤ (73728 * weightMass / smallK) * envelope D := by
  refine (div_le_div_of_nonneg_left (sq_nonneg _) (div_pos smallK_pos (by positivity))
    (K_lower D)).trans ?_
  rw [div_div_eq_mul_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (N_weighted D) smallK_pos.le

/-- This is the integrability conclusion of (LZ5). -/
theorem saving_integrable : Integrable saving := by
  have hm : Measurable saving := (N_measurable.pow_const 2).div K_measurable
  apply (envelope_integrable.const_mul (73728 * weightMass / smallK)).mono' hm.aestronglyMeasurable
  filter_upwards with D
  rw [Real.norm_eq_abs,abs_of_nonneg (saving_nonneg D)]
  exact saving_le D

end LZ
end Moat
