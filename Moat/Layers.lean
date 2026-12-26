module

public import Moat.Sublevel
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Layer decomposition with the exact boundary term of the cutoff in LZ1
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour MeasureTheory

namespace LZ

local notation "𝕍" => MeasureTheory.volume

variable {a : ℝ}

def layer (q k : Momentum) (s : ℝ) :=
  if radius q k ≤ s then 2/s^3 else 0

theorem integrate_cube (ha : 0 < a) (hb : a ≤ 8) :
    (∫ s in Set.Icc a (8:ℝ), 2/s^3) = 1/a^2 - 1/64 := by
  have hh : (0:ℝ) ∉ Set.uIcc a 8 := by
    rw [Set.uIcc_of_le hb]
    exact fun h => (not_le.mpr ha) h.1
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hb]
  have h (s : ℝ) : 2/s^3 = 2*s^(-3:ℤ) := by
    rw [zpow_neg]
    rfl
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul,integral_zpow (Or.inr ⟨by decide,hh⟩)]
  norm_num
  ring

theorem layer_inner (q k : Momentum) (ha : 0 < a) (hb : a ≤ 8) :
    (∫ s in Set.Icc a (8:ℝ), layer q k s) =
      1 / (max a (radius q k))^2 - 1/64 := by
  have he : layer q k = (Set.Ici (radius q k)).indicator (fun s => 2/s^3) := by
    ext s
    simp [layer,Set.indicator]
  have hs : Set.Icc a 8 ∩ Set.Ici (radius q k) = Set.Icc (max a (radius q k)) 8 := by
    ext s
    simp only [Set.mem_inter_iff,Set.mem_Icc,Set.mem_Ici,max_le_iff]
    tauto
  rw [he,setIntegral_indicator measurableSet_Ici,hs]
  exact integrate_cube (ha.trans_le (le_max_left _ _)) (max_le hb (radius_le q k))

theorem layer_outer (q : Momentum) (s : ℝ) :
    (∫ k in zone, layer q k s) = area q s * (2/s^3) := by
  have he : (fun k => layer q k s) = {k | radius q k ≤ s}.indicator (fun _ => 2/s^3) := by
    ext k
    simp [layer,Set.indicator]
  rw [he,setIntegral_indicator (measurableSet_le (radius_continuous q).measurable
    measurable_const),setIntegral_const,smul_eq_mul]
  rfl

theorem layer_integrable (q : Momentum) (ha : 0 < a) :
    Integrable (Function.uncurry (layer q))
      ((MeasureTheory.volume.restrict zone).prod (MeasureTheory.volume.restrict (Set.Icc a 8))) := by
  have hm : Measurable (Function.uncurry (layer q)) := by
    exact Measurable.ite (measurableSet_le ((radius_continuous q).measurable.comp measurable_fst)
      measurable_snd) (measurable_const.div (measurable_snd.pow_const _)) measurable_const
  have : IsFiniteMeasure (MeasureTheory.volume.restrict zone) :=
    isFiniteMeasure_restrict.mpr zone_compact.measure_lt_top.ne
  apply Integrable.of_bound hm.aestronglyMeasurable (2/a^3)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem measurableSet_Icc)] with x hx
  rw [Real.norm_eq_abs,Function.uncurry,layer]
  have hh := ha.trans_le hx.1
  split
  · rw [abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ ha.le hx.1 _)
  · rw [abs_zero]; positivity

theorem cutoff_layer (q k : Momentum) (ha : 0 < a) (hb : a ≤ 8) :
    (∫ s in Set.Icc a (8:ℝ), layer q k s) =
      cutoff q a k + {p | radius q p ≤ a}.indicator (fun _ => 1/a^2) k - 1/64 := by
  have hr : radius q k ^ 2 = h₂ (Q-q) k := radius_sq q k
  rw [layer_inner q k ha hb,cutoff,←hr]
  rcases le_or_gt (radius q k) a with h|h
  · rw [max_eq_left h,ite_eq_right (not_lt.mpr (pow_le_pow_left₀ (radius_nonneg _ _) h _)),
      Set.indicator_of_mem h,zero_add]
  · rw [max_eq_right h.le,ite_eq_left (pow_lt_pow_left₀ h ha.le (by decide)),
      Set.indicator_of_notMem (not_le.mpr h),add_zero]

theorem cutoff_integral (q : Momentum) (ha : 0 < a) (hb : a ≤ 8) :
    (∫ k in zone, cutoff q a k) =
      MeasureTheory.volume.real zone / 64 +
        (∫ s in Set.Icc a (8:ℝ), area q s * (2/s^3)) - area q a/a^2 := by
  have h := integral_integral_swap (layer_integrable q ha)
  have hm := measurableSet_le (radius_continuous q).measurable (measurable_const (a := a))
  have : IsFiniteMeasure (MeasureTheory.volume.restrict zone) :=
    isFiniteMeasure_restrict.mpr zone_compact.measure_lt_top.ne
  have hi := cutoff_integrable q ha
  have hj := (integrable_const (μ := MeasureTheory.volume.restrict zone) (1/a^2)).indicator hm
  simp_rw [cutoff_layer q _ ha hb,layer_outer] at h
  rw [integral_sub (f := fun x => cutoff q a x +
      {p | radius q p ≤ a}.indicator (fun _ => 1/a^2) x) (hi.add hj) (integrable_const (1/64 : ℝ)),integral_add hi hj,
    setIntegral_indicator hm,setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul] at h
  rw [←h,area,sublevel]
  ring

end LZ
end Moat
