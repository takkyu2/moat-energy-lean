module

public import Moat.LogPowerSpec

/-! # The logarithmic exponent after removing the density power
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace


namespace Spec

def LogExponent : Prop :=
  ∀ (γ : ℝ), 0 < γ → ∀ u : Repulsion,
    Tendsto (fun n => log (energy γ u n / (γ*n^(5/2:ℝ))) / log (ell n))
      (𝓝[>] 0) (𝓝 (-(1/2)))

end Spec
end Moat
