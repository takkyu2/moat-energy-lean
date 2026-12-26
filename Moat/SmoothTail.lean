module

public import Moat.SmoothCut

/-! # Removing the boundary and infinity with an arbitrarily small integral loss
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

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {H : E → ℝ} {φ : ℕ → E → ℝ}

theorem miss {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) : (a - 1)^2 ≤ 1 := by
  nlinarith [ha.1,ha.2]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem tail (hH : Integrable H μ)
    (hφ : ∀ n, Continuous (φ n)) (hr : ∀ n x, φ n x ∈ Set.Icc (0 : ℝ) 1)
    (he : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, φ n x = 1) :
    (∀ n, Integrable (fun x => H x * (φ n x - 1)^2) μ) ∧
    Tendsto (fun n => ∫ x, H x * (φ n x - 1)^2 ∂μ) atTop (𝓝 0) := by
  have hm (n) : AEStronglyMeasurable (fun x => H x * (φ n x - 1)^2) μ :=
    hH.1.mul (((hφ n).sub continuous_const).pow 2).aestronglyMeasurable
  have hb (n) : ∀ᵐ x ∂μ, ‖H x * (φ n x - 1)^2‖ ≤ ‖H x‖ := by
    filter_upwards with x
    rw [norm_mul,Real.norm_eq_abs ((φ n x - 1)^2),abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (miss (hr n x))
  refine ⟨fun n => hH.norm.mono' (hm n) (hb n),?_⟩
  rw [← integral_zero E ℝ (μ := μ)]
  refine tendsto_integral_of_dominated_convergence _ hm hH.norm hb ?_
  filter_upwards [he] with x hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hx] with n hn
  simp [hn]

end SmoothCut
end Moat
