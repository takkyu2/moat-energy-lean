module

public import Moat.LZChange
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! # Absolute convergence of the dimensionless three-variable subtraction (LZ4)
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour MeasureTheory

namespace LZ

local notation "𝕍" => MeasureTheory.volume

theorem plane_haar : (𝕍 : Measure Momentum).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

theorem triple_haar : (𝕍 : Measure Triple).IsAddHaarMeasure := by
  have := plane_haar
  rw [Measure.volume_eq_prod]
  infer_instance

attribute [local instance] plane_haar triple_haar

def denom (x : Triple) := x.1.1^2 + x.1.2^2 + x.2^2
def diagonal (x : Triple) := 1 / (denom x * (denom x + 2))
def lorentz (t : ℝ) := (1 + t^2)⁻¹

def cross (x : Triple) := lorentz x.1.1 * lorentz x.1.2 * lorentz x.2

def bare (x : Triple) :=
  (lorentz x.1.2 + lorentz x.2)^2 / (denom x + 2) -
  ((lorentz x.1.2)^2 + (lorentz x.2)^2) / denom x

theorem triple_dim : Module.finrank ℝ Triple = 3 := by
  simp [Triple,Momentum,Module.finrank_prod]

theorem denom_ge (x : Triple) : ‖x‖^2 ≤ denom x := by
  simp only [Prod.norm_def,Real.norm_eq_abs,denom]
  rcases le_total |x.1.1| |x.1.2| with h | h
  · rw [max_eq_right h]
    rcases le_total |x.1.2| |x.2| with h'|h'
    · rw [max_eq_right h',sq_abs]; nlinarith [sq_nonneg x.1.1,sq_nonneg x.1.2]
    · rw [max_eq_left h',sq_abs]; nlinarith [sq_nonneg x.1.1,sq_nonneg x.2]
  · rw [max_eq_left h]
    rcases le_total |x.1.1| |x.2| with h'|h'
    · rw [max_eq_right h',sq_abs]; nlinarith [sq_nonneg x.1.1,sq_nonneg x.1.2]
    · rw [max_eq_left h',sq_abs]; nlinarith [sq_nonneg x.1.2,sq_nonneg x.2]

theorem diagonal_measurable : Measurable diagonal := by
  unfold diagonal denom
  fun_prop

theorem diagonal_nonneg (x : Triple) : 0 ≤ diagonal x := by
  unfold diagonal denom
  positivity

theorem diagonal_near :
    IntegrableOn diagonal (Metric.ball 0 1) := by
  apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2)
    (by norm_num [triple_dim]) (by norm_num [triple_dim]) _ diagonal_measurable.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (diagonal_nonneg _),rpow_neg (norm_nonneg _),rpow_two,one_mul]
  by_cases hx : x = 0
  · simp [hx,diagonal,denom]
  rw [diagonal,←one_div]
  apply one_div_le_one_div_of_le (pow_pos (norm_pos_iff.mpr hx) _)
  nlinarith [denom_ge x,sq_nonneg (denom x),sq_nonneg ‖x‖]

theorem triple_decay : Integrable (fun x : Triple => ((1+‖x‖^2)^2)⁻¹) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := Triple) (μ := 𝕍)
    (r := 4) (by norm_num [triple_dim])
  rw [show -(4:ℝ)/2 = -2 by norm_num] at h
  refine h.congr (Eventually.of_forall fun x => ?_)
  dsimp
  rw [rpow_neg (by positivity),rpow_two]

theorem diagonal_far :
    IntegrableOn diagonal (Metric.ball 0 1)ᶜ := by
  refine Integrable.mono' ((triple_decay.const_mul 2).integrableOn)
    diagonal_measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_ball.compl)] with x hx
  have hx' : 1 ≤ ‖x‖ := by simpa using hx
  have hb : 1 ≤ denom x := by nlinarith [denom_ge x]
  have hn : 0 < denom x := by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg (diagonal_nonneg _),diagonal,←div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖x‖^2)
    (add_le_add_right (denom_ge x) 1) 2]

theorem diagonal_integrable : Integrable diagonal := by
  have h := diagonal_near.union diagonal_far
  rwa [Set.union_compl_self,integrableOn_univ] at h

theorem cross_integrable : Integrable cross :=
  (integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq).mul_prod integrable_inv_one_add_sq

theorem lorentz_pos (t : ℝ) : 0 < lorentz t := by unfold lorentz; positivity

theorem lorentz_le (t : ℝ) : lorentz t ≤ 1 := by
  rw [lorentz,inv_le_one₀ (by positivity)]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem cross_bound (x : Triple) :
    2 * lorentz x.1.2 * lorentz x.2 / (denom x + 2) ≤ 2 * cross x := by
  rw [cross,div_eq_mul_inv,show 2*(lorentz x.1.1*lorentz x.1.2*lorentz x.2) =
    2*lorentz x.1.2*lorentz x.2*lorentz x.1.1 by ring]
  have := lorentz_pos x.1.2
  have := lorentz_pos x.2
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [lorentz]
  apply inv_anti₀ (by positivity : 0 < 1+x.1.1^2)
  unfold denom
  nlinarith [sq_nonneg x.1.2,sq_nonneg x.2]

theorem bare_bound {x : Triple} (h : x ≠ 0) :
    ‖bare x‖ ≤ 2 * cross x + 4 * diagonal x := by
  have hb : 0 < denom x := lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr h) _) (denom_ge x)
  have he : bare x =
      2 * lorentz x.1.2 * lorentz x.2 / (denom x + 2) -
      2 * ((lorentz x.1.2)^2 + (lorentz x.2)^2) * diagonal x := by
    rw [bare,diagonal]
    field_simp
    ring
  have := lorentz_pos x.1.2
  have := lorentz_pos x.2
  have hd := diagonal_nonneg x
  rw [he,Real.norm_eq_abs]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  refine add_le_add (cross_bound x) (mul_le_mul_of_nonneg_right ?_ hd)
  nlinarith [lorentz_le x.1.2,lorentz_le x.2]

theorem bare_integrable : Integrable bare := by
  have hm : Measurable bare := by unfold bare lorentz denom; fun_prop
  refine ((cross_integrable.const_mul 2).add
    (diagonal_integrable.const_mul 4)).mono' hm.aestronglyMeasurable ?_
  have hn : ∀ᵐ x : Triple, x ≠ 0 := by simp [ae_iff]
  filter_upwards [hn] with x hx
  exact bare_bound hx

end LZ
end Moat
