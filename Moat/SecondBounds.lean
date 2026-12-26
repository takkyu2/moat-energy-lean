module

public import Moat.SecondRoot

/-! # Three lower bounds uniform in the overall energy scale
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour
theorem additive_lower (u : Repulsion) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in 𝓝[>] (0:ℝ), ∀ γ : ℝ, 0 < γ →
      γ*(E₀ n/phaseI-C*E₁ n) ≤ energy γ u n := by
  obtain ⟨C,hC,h⟩ := Ruler.lower u
  have hi := phaseI_pos
  refine ⟨C/phaseI^2,by positivity,?_⟩
  filter_upwards [h,Dilute.small] with n he hn
  intro γ hγ
  exact mul_le_mul_of_nonneg_left (Second.additive_bound hn.1 hn.2.2 hC he) hγ.le

theorem loglog_lower (u : Repulsion) : Spec.LogLogLower u := by
  obtain ⟨C,hC,h⟩ := Ruler.lower u
  have hi := phaseI_pos
  refine ⟨C/phaseI,by positivity,?_⟩
  filter_upwards [h,Dilute.small] with n he hn
  intro γ hγ
  exact Second.normal_lower hγ hn.1 hn.2.2 (div_pos hC hi)
    (Second.ratio_bound hγ hn.1 hn.2.2 hC he)

theorem residual_ceiling (u : Repulsion) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in 𝓝[>] (0:ℝ), ∀ γ : ℝ, 0 < γ →
      residual γ u n ≤ C := by
  obtain ⟨C,hC,h⟩ := Ruler.lower u
  have hi := phaseI_pos
  refine ⟨2*(C/phaseI)+(C/phaseI)^2,by positivity,?_⟩
  filter_upwards [h,Dilute.small] with n he hn
  intro γ hγ
  exact Second.residual_bound hγ hn.1 hn.2.1 hn.2.2 (div_pos hC hi)
    (Second.ratio_bound hγ hn.1 hn.2.2 hC he)

end Moat
