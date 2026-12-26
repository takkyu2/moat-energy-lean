module

public import Moat.DiluteSpec

/-! # Explicit uniform bounds on a single deleted neighborhood of zero
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Filter Topology
open scoped ComplexConjugate InnerProductSpace


def Spec.PowerBounds : Prop :=
  ∀ᶠ n in 𝓝[>] (0:ℝ), ∀ (γ : ℝ), 0 < γ → ∀ u : Repulsion,
    γ * n ^ (1199/400 : ℝ) / (1+54*u.inverse) ≤ energy γ u n ∧
      energy γ u n ≤ 256000000000 * γ * diluteScale n

/-- Uniform comparison for both interactions with a variable lower exponent. -/
def Spec.PolynomialBounds (p : ℝ) : Prop :=
  ∀ᶠ n in 𝓝[>] (0:ℝ), ∀ (γ : ℝ), 0 < γ → ∀ u : Repulsion,
    γ * n ^ p / (1+54*u.inverse) ≤ energy γ u n ∧
      energy γ u n ≤ 256000000000 * γ * diluteScale n

end Moat
