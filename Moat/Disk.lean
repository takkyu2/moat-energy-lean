module

public import Moat.LZBase

/-! # Euclidean unit disk and linearized ellipses in the product measure
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour MeasureTheory

namespace LZ

namespace Mid

local notation "𝕍" => MeasureTheory.volume

def disk : Set Momentum := {x | x.1^2+x.2^2 ≤ 1}

theorem disk_measurable : MeasurableSet disk := by
  unfold disk
  apply measurableSet_le <;> fun_prop

theorem disk_integrable : Integrable (disk.indicator (1 : Momentum → ℝ)) := by
  have hi : disk ⊆ Set.Icc (-1:ℝ) 1 ×ˢ Set.Icc (-1:ℝ) 1 := by
    intro v hv
    change v.1^2 + v.2^2 ≤ 1 at hv
    exact ⟨abs_le.mp (by nlinarith [sq_abs v.1,sq_nonneg v.2]),
      abs_le.mp (by nlinarith [sq_abs v.2,sq_nonneg v.1])⟩
  exact (integrable_indicator_iff disk_measurable).mpr (integrableOn_const
    (lt_of_le_of_lt (measure_mono hi) (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne)

theorem disk_slice (x : ℝ) : (∫ y : ℝ, disk.indicator 1 (x,y)) = 2 * √(1-x^2) := by
  rcases le_or_gt (x^2) 1 with h|h
  · let u := √(1-x^2)
    have hu : 0 ≤ u := sqrt_nonneg _
    have hh : u^2 = 1-x^2 := sq_sqrt (by linarith)
    have he : (fun y : ℝ => disk.indicator (1 : Momentum → ℝ) (x,y)) = (Set.Icc (-u) u).indicator 1 := by
      ext y
      have hy : (x,y) ∈ disk ↔ y ∈ Set.Icc (-u) u := by
        change x^2+y^2 ≤ 1 ↔ -u ≤ y ∧ y ≤ u
        rw [←abs_le]
        have h₁ : |y| ≤ u ↔ y^2 ≤ u^2 := by rw [sq_le_sq,abs_of_nonneg hu]
        rw [h₁,hh,le_sub_iff_add_le',add_comm]
      simp [Set.indicator,hy]
    rw [he,integral_indicator_one measurableSet_Icc,Real.volume_real_Icc,
      max_eq_left (by linarith)]
    dsimp [u]
    ring
  · have hh (y : ℝ) : (x,y) ∉ disk := by simp [disk]; nlinarith [sq_nonneg y]
    simp only [Set.indicator_of_notMem (hh _),integral_zero,sqrt_eq_zero_of_nonpos
      (sub_nonpos.mpr h.le),mul_zero]

theorem disk_area : (∫ x, disk.indicator (1 : Momentum → ℝ) x) = π := by
  have hi : Integrable (disk.indicator (1 : Momentum → ℝ)) ((𝕍 : Measure ℝ).prod 𝕍) :=
    disk_integrable
  rw [Measure.volume_eq_prod,integral_prod _ hi]
  simp_rw [disk_slice,integral_const_mul]
  have ht : (∫ x : ℝ, √(1-x^2)) = π/2 := by
    rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-1:ℝ) 1),
      integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num)]
    · exact integral_sqrt_one_sub_sq
    · intro x hx
      have hh : 1 < |x| := lt_of_not_ge fun h => hx (abs_le.mp h)
      exact sqrt_eq_zero_of_nonpos (by nlinarith [sq_abs x])
  rw [ht]
  ring

def slopeY (q v : Momentum) := sin q.1 * v.1 + sin q.2 * v.2

def linLength (q v : Momentum) := √(v.1^2 + slopeY q v ^ 2)

def ellipse (q c : Momentum) (r : ℝ) := {k | linLength q (k-c) ≤ r}

theorem ellipse_measurable (q c : Momentum) (r : ℝ) : MeasurableSet (ellipse q c r) := by
  unfold ellipse linLength slopeY
  apply measurableSet_le <;> fun_prop

variable {q : Momentum} {r : ℝ}

theorem slope_scale (hj : 0 < J q) :
    Scales (fun v : Momentum => (v.1,slopeY q v)) (1 / J q) := by
  have h : sin q.2 ≠ 0 := abs_pos.mp hj
  let f : ℝ → ℝ → ℝ := fun x y => sin q.1*x + sin q.2*y
  have hf : ∀ x, Measure.map (f x) 𝕍 = ENNReal.ofReal (1/J q) • 𝕍 := by
    intro x
    have hs := (measurePreserving_add_left _ (sin q.1*x)).comp (scales_mul h)
    simpa only [abs_inv,one_div,J,f,Function.comp_def] using hs.map_eq
  have h₁ := (MeasurePreserving.id (𝕍 : Measure ℝ)).skew_product
    (g := f) (μc := 𝕍) (by unfold f Function.uncurry; fun_prop) (Eventually.of_forall hf)
  rw [Measure.prod_smul_right] at h₁
  exact h₁

theorem ellipse_measure (hj : 0 < J q) (c : Momentum) (hr : 0 < r) :
    MeasureTheory.volume.real (ellipse q c r) = π*r^2/J q := by
  let f : Momentum → Momentum := fun k => ((k-c).1/r,slopeY q (k-c)/r)
  have hs : Scales f (1/J q * (r*r)) := by
    have hm := scales_comp (by positivity) (slope_scale hj)
      (scales_prod hr.le (scales_div hr) (scales_div hr))
    have := plane_haar
    simpa only [f,Scales,Function.comp_def,Prod.map,sub_eq_add_neg] using hm.comp (measurePreserving_add_right
      (𝕍 : Measure Momentum) (-c))
  have ht := (scales_integral (by positivity) hs disk_integrable).2
  have he : (fun k => disk.indicator (1 : Momentum → ℝ) (f k)) =
      (ellipse q c r).indicator 1 := by
    ext k
    have hi : f k ∈ disk ↔ k ∈ ellipse q c r := by
      simp only [f,disk,ellipse,Set.mem_ofPred_eq,linLength,div_pow,←add_div,
        div_le_one (by positivity : 0 < r^2),sqrt_le_left hr.le]
    simp only [Set.indicator,hi,Pi.one_apply]
  rw [he,integral_indicator_one (ellipse_measurable q c r),disk_area] at ht
  rw [ht]
  ring

end Mid
end LZ
end Moat
