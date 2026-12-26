module

public import Moat.MKSpec

/-! # The second logarithm and a bounded normalized energy remainder
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Spec

/-- A common threshold for the upper bound for all repulsions. -/
def LogLogUpper : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in 𝓝[>] (0:ℝ), ∀ γ : ℝ, 0 < γ → ∀ u : Repulsion,
    Contour.phaseI * energy γ u n / (γ * diluteScale n) ≤
      1 - log (ell n)/(2*ell n) + C/ell n

/-- The lower constant and threshold may depend on the fixed repulsion. -/
def LogLogLower (u : Repulsion) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in 𝓝[>] (0:ℝ), ∀ γ : ℝ, 0 < γ →
    1 - log (ell n)/(2*ell n) - C/ell n ≤
      Contour.phaseI * energy γ u n / (γ * diluteScale n)

end Spec
end Moat
