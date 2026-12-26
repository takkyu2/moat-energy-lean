module

public import Moat.Density
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Orders in the dilute limit, independent of the variational construction
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Filter Topology Real
open scoped ComplexConjugate InnerProductSpace

attribute [local instance 2000] SpecNumerals.two SpecNumerals.four SpecNumerals.five

def ell (n : ℝ) := log (1/n)
def diluteScale (n : ℝ) := n ^ (5/2 : ℝ) / √(ell n)

namespace Spec

/-- A common upper constant and common neighborhood for all positive
repulsions, including the compression. -/
def UpperOrder : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℝ in 𝓝[>] 0,
    ∀ (γ : ℝ) (_ : 0 < γ) (u : Repulsion), energy γ u n ≤ C * γ * diluteScale n

/-- The lower constant and the starting density can depend on u. -/
def LowerOrder : Prop :=
  ∀ u : Repulsion, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℝ in 𝓝[>] 0,
    ∀ (γ : ℝ) (_ : 0 < γ), c * γ * diluteScale n ≤ energy γ u n

end Spec
end Moat
