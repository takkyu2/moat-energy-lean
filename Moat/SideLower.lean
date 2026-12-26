module

public import Moat.BoxTransfer
public import Moat.SidePower

/-! # Uniform two-sided bounds with lower exponent 75/26
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace


theorem lower_75 {γ n : ℝ} (hγ : 0 < γ) (u : Repulsion) (hn : 0 < n)
    (hn' : n < 1/2) (hs : 10000000000000000 * BoxTransfer.root 2080 n < 1) :
    γ * n ^ (75/26 : ℝ) / (1+54*u.inverse) ≤ energy γ u n :=
  BoxTransfer.lower (k:=6000) (by decide : 0 < 2080) (by norm_num)
    Side.hard_excludes hγ u hn hn' hs

theorem bounds_75 : Spec.PolynomialBounds (75/26) :=
  BoxTransfer.both (k:=6000) (by decide : 0 < 2080) (by norm_num) Side.hard_excludes

end Moat
