module

public import Moat.MKSpec

/-! # One-sided sharp coefficient, uniform in interaction and kinetic strength
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Spec

/-- A common density threshold for all finite repulsions and for hard core. -/
def LeadingUpper : Prop :=
  ∀ d : ℝ, 1/Contour.phaseI < d → ∀ᶠ n in 𝓝[>] (0:ℝ),
    ∀ γ : ℝ, 0 < γ → ∀ u : Repulsion, energy γ u n < γ * (d * diluteScale n)

end Spec
end Moat
