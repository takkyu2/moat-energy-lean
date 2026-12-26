module

public import Moat.Layers
public import Moat.Tilt

/-! # Bounds on the convergent remainder in the sublevel-set formula
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour MeasureTheory

namespace LZ

local notation "𝕍" => MeasureTheory.volume

/-- A common numerical overestimate for both the Taylor error and the
reciprocal range of the local charts. -/
def areaC : ℝ := 10^16
def tiny (q : Momentum) := (J q)^2 / areaC

def SharpArea (q : Momentum) : Prop :=
  ∀ s : ℝ, 0 < s → s ≤ tiny q →
    |area q s - 2*π*s^2/J q| ≤ areaC * s^3 / (J q)^3

def WideArea (q : Momentum) : Prop :=
  ∀ s : ℝ, 0 < s → area q s ≤ areaC * s^2/J q

def distortion (q : Momentum) (s : ℝ) :=
  (area q s - 2*π*s^2/J q) * (2/s^3)

def tail (q : Momentum) := ∫ s in Set.Ioc (0:ℝ) 8, distortion q s

variable {q : Momentum} {s a : ℝ}

theorem areaC_large : 16 ≤ areaC := by norm_num [areaC]
theorem areaC_pos : 0 < areaC := by norm_num [areaC]

theorem tiny_pos (h : 0 < J q) : 0 < tiny q := div_pos (by positivity) areaC_pos
theorem tiny_le (q : Momentum) : tiny q ≤ 8 := by
  rw [tiny,div_le_iff₀ areaC_pos]
  linarith [areaC_large,pow_le_one₀ (show 0 ≤ J q from abs_nonneg _) (J_le q) (n := 2)]

theorem distortion_measurable (q : Momentum) : Measurable (distortion q) := by
  have hm := (area_mono q).measurable
  unfold distortion
  fun_prop

theorem distortion_here (hs : SharpArea q) (hp : 0 < s) (ht : s ≤ tiny q) :
    ‖distortion q s‖ ≤ 2*areaC / (J q)^3 := by
  rw [Real.norm_eq_abs,distortion,abs_mul,abs_of_pos (by positivity : 0 < 2/s^3)]
  apply (mul_le_mul_of_nonneg_right (hs s hp ht) (by positivity : 0 ≤ 2/s^3)).trans
  exact le_of_eq (by field_simp)

theorem distortion_away (hw : WideArea q) (hj : 0 < J q) (hp : 0 < s) :
    ‖distortion q s‖ ≤ (4*areaC/J q) * s⁻¹ := by
  have hl : |area q s - 2*π*s^2/J q| ≤ 2*areaC*s^2/J q := by
    have h₁ : 2*π*s^2/J q ≤ areaC*s^2/J q := by
      gcongr; linarith [pi_lt_four,areaC_large]
    rw [abs_sub_le_iff,show 2*areaC*s^2/J q = 2*(areaC*s^2/J q) by ring]
    constructor <;> linarith [area_nonneg q s,hw s hp,
      show 0 ≤ 2*π*s^2/J q by positivity]
  rw [Real.norm_eq_abs,distortion,abs_mul,abs_of_pos (by positivity : 0 < 2/s^3)]
  apply (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 2/s^3)).trans
  exact le_of_eq (by field_simp; ring)

theorem inv_integrable (ha : 0 < a) :
    IntegrableOn (fun s : ℝ => s⁻¹) (Set.Ioc a 8) :=
  ((continuousOn_id (s := Set.Icc a (8:ℝ))).inv₀ (fun _ h => (ha.trans_le h.1).ne')).integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self

theorem log_integral (ha : 0 < a) (hb : a ≤ 8) :
    (∫ s in Set.Ioc a (8:ℝ), s⁻¹) = log (8/a) := by
  rw [←intervalIntegral.integral_of_le hb,integral_inv]
  rw [Set.uIcc_of_le hb]
  exact fun h => (not_le.mpr ha) h.1

theorem distortion_integrable (hs : SharpArea q) (hw : WideArea q) (hj : 0 < J q) :
    IntegrableOn (distortion q) (Set.Ioc 0 8) := by
  rw [←Set.Ioc_union_Ioc_eq_Ioc (tiny_pos hj).le (tiny_le q)]
  apply IntegrableOn.union
  · refine Integrable.of_bound (distortion_measurable q).aestronglyMeasurable
      (2*areaC / (J q)^3) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact distortion_here hs ht.1 ht.2
  · refine ((inv_integrable (tiny_pos hj)).const_mul (4*areaC/J q)).mono'
      (distortion_measurable q).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact distortion_away hw hj ((tiny_pos hj).trans ht.1)

theorem tail_split (hi : IntegrableOn (distortion q) (Set.Ioc 0 8)) (ha : 0 ≤ a) (hb : a ≤ 8) :
    tail q = (∫ s in Set.Ioc 0 a, distortion q s) + ∫ s in Set.Ioc a 8, distortion q s := by
  rw [tail,←Set.Ioc_union_Ioc_eq_Ioc ha hb]
  exact setIntegral_union (Set.disjoint_left.mpr fun _ h g => (not_le.mpr g.1) h.2)
    measurableSet_Ioc (hi.mono_set (Set.Ioc_subset_Ioc_right hb))
      (hi.mono_set (Set.Ioc_subset_Ioc_left ha))

theorem distortion_integral_here (hs : SharpArea q) (ha : 0 ≤ a) (ht : a ≤ tiny q) :
    |∫ s in Set.Ioc 0 a, distortion q s| ≤ a * (2*areaC / (J q)^3) := by
  have h : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ioc 0 a),
      ‖distortion q s‖ ≤ 2*areaC / (J q)^3 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h
    exact distortion_here hs h.1 (h.2.trans ht)
  have hi := norm_integral_le_of_norm_le (integrable_const _) h
  rwa [Real.norm_eq_abs,setIntegral_const,smul_eq_mul,Real.volume_real_Ioc,sub_zero,max_eq_left ha] at hi

theorem distortion_integral_away (hw : WideArea q) (hj : 0 < J q) :
    |∫ s in Set.Ioc (tiny q) 8, distortion q s| ≤ 4*areaC / J q * log (8/tiny q) := by
  have hh : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ioc (tiny q) 8),
      ‖distortion q s‖ ≤ 4*areaC / J q * s⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h
    exact distortion_away hw hj ((tiny_pos hj).trans h.1)
  have hi := norm_integral_le_of_norm_le ((inv_integrable (tiny_pos hj)).const_mul _) hh
  rwa [Real.norm_eq_abs,integral_const_mul,log_integral (tiny_pos hj) (tiny_le q)] at hi

theorem tail_bound (hs : SharpArea q) (hw : WideArea q) (hj : 0 < J q) :
    |tail q| ≤ (2 + 4*areaC * (log 8 + log areaC + 2*|log (J q)|)) / J q := by
  have hi := distortion_integrable hs hw hj
  rw [tail_split hi (tiny_pos hj).le (tiny_le q)]
  refine (abs_add_le _ _).trans ((add_le_add
    (distortion_integral_here hs (tiny_pos hj).le le_rfl) (distortion_integral_away hw hj)).trans ?_)
  have hlog := log_nonpos hj.le (J_le q)
  have h₀ := areaC_pos
  rw [log_div (by norm_num) (tiny_pos hj).ne',tiny,log_div (by positivity) h₀.ne',
    log_pow,abs_of_nonpos hlog]
  push_cast
  exact le_of_eq (by field_simp; ring)

end LZ
end Moat
