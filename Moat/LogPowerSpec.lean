module

public import Moat.OrderSpec

/-! # The logarithmic interval and the density exponent
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace


namespace Spec

/-- A common density range for all positive scales and both interactions.
The power of the logarithm in the lower bound is a parameter. -/
def LogPower (C p : ℝ) : Prop :=
  ∀ᶠ n in 𝓝[>] (0:ℝ), ∀ (γ : ℝ), 0 < γ → ∀ u : Repulsion,
    γ * (n ^ (5/2:ℝ) / (C * ell n ^ p)) / (1 + 54*u.inverse) ≤ energy γ u n ∧
      energy γ u n ≤ 256000000000 * γ * diluteScale n

/-- The density limit is taken after the canonical thermodynamic limit. -/
def EnergyExponent : Prop :=
  ∀ (γ : ℝ), 0 < γ → ∀ u : Repulsion,
    Tendsto (fun n => log (energy γ u n) / log n) (𝓝[>] 0) (𝓝 (5/2))

end Spec
end Moat
