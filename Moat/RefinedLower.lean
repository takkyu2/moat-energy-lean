module

public import Moat.BoxTransfer
public import Moat.RefinedScales

/-! # Uniform two-sided bounds with lower exponent 47/16
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace


theorem lower_47 {γ n : ℝ} (hγ : 0 < γ) (u : Repulsion) (hn : 0 < n)
    (hn' : n < 1/2) (hs : 10000000000000000 * BoxTransfer.root 1600 n < 1) :
    γ * n ^ (47/16 : ℝ) / (1+54*u.inverse) ≤ energy γ u n :=
  BoxTransfer.lower (k:=4700) (by decide : 0 < 1600) (by norm_num)
    Refined.hard_excludes hγ u hn hn' hs

theorem bounds_47 : Spec.PolynomialBounds (47/16) :=
  BoxTransfer.both (k:=4700) (by decide : 0 < 1600) (by norm_num) Refined.hard_excludes

end Moat
