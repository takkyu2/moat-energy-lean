module

public import Moat.FiniteIntegrals

/-! # A uniform quantitative bound on the change of the area remainder
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Melt

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ

variable {a s : ℝ} {q : Momentum}

def damp (a s : ℝ) := (s^2 / (s^2+a^2))^2

theorem damp_continuous (ha : 0 < a) : Continuous (damp a) := by
  refine ((continuous_id.pow 2).div ((continuous_id.pow 2).add continuous_const)
    (fun x => ?_)).pow 2
  dsimp
  positivity

theorem damp_mem (ha : 0 < a) (s : ℝ) : damp a s ∈ Set.Icc (0:ℝ) 1 := by
  have h : s^2 / (s^2+a^2) ≤ 1 := div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
  exact ⟨sq_nonneg _,pow_le_one₀ (by positivity) h⟩

theorem damp_bound (ha : 0 < a) (s : ℝ) :
    |damp a s - 1| ≤ 2*a^2 * (1 / (s^2+a^2)) := by
  rw [abs_of_nonpos (sub_nonpos.mpr (damp_mem ha s).2),damp]
  field_simp
  nlinarith [sq_nonneg (a^2)]

theorem distortion_cap (hs : SharpArea q) (hw : WideArea q) (hj : 0 < J q)
    (hp : 0 < s) : ‖distortion q s‖ ≤ 4*areaC^2/(J q)^3 := by
  rcases le_or_gt s (tiny q) with ht|ht
  · refine (distortion_here hs hp ht).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    nlinarith [areaC_large]
  · refine (distortion_away hw hj hp).trans ?_
    have := areaC_pos
    have hh := (div_lt_iff₀ areaC_pos).mp ht
    field_simp
    nlinarith

theorem damp_integrable (hi : IntegrableOn (distortion q) (Set.Ioc 0 8)) (ha : 0 < a) :
    IntegrableOn (fun s => distortion q s * damp a s) (Set.Ioc 0 8) := by
  refine hi.norm.mono' ?_ ?_
  · exact ((distortion_measurable q).mul (damp_continuous ha).measurable).aestronglyMeasurable
  filter_upwards with s
  rw [norm_mul,Real.norm_eq_abs (damp a s),abs_of_nonneg (damp_mem ha s).1]
  exact mul_le_of_le_one_right (norm_nonneg _) (damp_mem ha s).2

end Melt
end Moat
