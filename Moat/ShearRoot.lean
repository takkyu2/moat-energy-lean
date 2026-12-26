module

public import Moat.AtlasSum
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! # A logarithmic majorant with the exact coefficient for the regularized root
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Shear
open Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L}
    {x y a b c d t e δ u v : ℝ}


def axis (δ x : ℝ) := 1 / √(x^2 + δ^2)
def cap (δ : ℝ) := (Set.Icc (-5:ℝ) 5).indicator (axis δ)

theorem derivative (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (fun y => arsinh (y/δ)) (axis δ x) x := by
  have he := (hasDerivAt_arsinh (x/δ)).comp x ((hasDerivAt_id' x).div_const δ)
  have hh : 1+(x/δ)^2 = (x^2+δ^2)/δ^2 := by field_simp; ring
  rw [hh,sqrt_div (by positivity),sqrt_sq hδ.le] at he
  rw [show axis δ x = (√(x^2+δ^2)/δ)⁻¹ * (1/δ) by rw [axis];field_simp]
  exact he

theorem axis_int (hδ : 0 < δ) : Integrable (cap δ) ∧
    (∫ x, cap δ x) = 2 * arsinh (5/δ) := by
  have hc : Continuous (axis δ) := by
    unfold axis
    exact continuous_const.div (by fun_prop) (fun _ => by positivity)
  refine ⟨(integrable_indicator_iff measurableSet_Icc).mpr hc.continuousOn.integrableOn_Icc,?_⟩
  rw [cap,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le (by norm_num : (-5:ℝ) ≤ 5),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => derivative hδ x)
      (hc.intervalIntegrable ..),neg_div,arsinh_neg]
  ring

theorem axis_bound (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    (∫ x, cap δ x) ≤ 2 * log (11/δ) := by
  rw [(axis_int hδ).2,arsinh]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply log_le_log (by positivity)
  have he : √(1+(5/δ)^2) ≤ 6/δ := by
    rw [sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    field_simp
    nlinarith
  linarith only [he,show 5/δ+6/δ=11/δ by ring]

theorem cell_cap (hs : step L ≤ 1) (h : x ∈ cell i) : cap δ x = axis δ x :=
  Set.indicator_of_mem (show x ∈ Set.Icc (-5:ℝ) 5 from
    ⟨by linarith [h.1,(node_mem i).1,pi_lt_four],
     by linarith [h.2,(node_mem i).2,pi_lt_four]⟩) _

end Shear
end Moat
