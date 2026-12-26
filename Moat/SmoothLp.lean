module

public import Mathlib.Analysis.Normed.Lp.SmoothApprox

public import Moat.LZSecond

/-! # Smooth real L² approximation with a squared-integral error
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace SmoothCut

open MeasureTheory
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]

theorem approximate {f : E → ℝ} (hf : MemLp f 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∫ x, (g x - f x)^2 ∂μ) ≤ ε := by
  obtain ⟨g,hg,hg',h⟩ := hf.exist_eLpNorm_sub_le (by simp) (by norm_num)
    (Real.sqrt_pos.2 hε)
  refine ⟨g,hg',hg,?_⟩
  have hm : MemLp g 2 μ := hg'.continuous.memLp_of_hasCompactSupport hg
  rw [eLpNorm_sub_comm,(hm.sub hf).eLpNorm_eq_integral_rpow_norm (by simp) (by simp)] at h
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs,Pi.sub_apply,
    ← one_div,← Real.sqrt_eq_rpow] at h
  exact (Real.sqrt_le_sqrt_iff hε.le).mp ((ENNReal.ofReal_le_ofReal_iff
    (Real.sqrt_nonneg _)).mp h)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] [IsFiniteMeasureOnCompacts μ] in
theorem square {f : E → ℝ} (hf : MemLp f 2 μ) : Integrable (fun x => (f x)^2) μ := by
  have h : MemLp f (↑(2:ℕ)) μ := by simpa
  simpa only [Real.norm_eq_abs,sq_abs] using h.integrable_norm_pow (by decide)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem trim {f φ : E → ℝ} {B : ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    MemLp (fun x => φ x * f x) 2 μ := by
  have hg : MemLp φ 2 μ := hφ.memLp_of_hasCompactSupport hc
  refine (hg.mul_const B).mono ((hφ.measurable.mul hf).aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  simp only [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((hb x).trans (le_abs_self _)) (abs_nonneg _)

end SmoothCut
end Moat
