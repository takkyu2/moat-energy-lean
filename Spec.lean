module

public import Moat.Model
public import Moat.MKSpec
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! # Target statements. No proof placeholders.
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Filter Topology
open scoped ComplexConjugate InnerProductSpace

attribute [local instance 2000] SpecNumerals.two SpecNumerals.four SpecNumerals.five

namespace Spec

/-- This specification makes the 1/L normalization visible independently
of the implementation of the Fourier transform. -/
def ak {L : ℕ} [NeZero L] (k : Site L) (ψ : Wave (Site L)) :=
  ∑ x : Site L, conj (ZMod.stdAddChar (k.1*x.1 + k.2*x.2) / (L : ℂ)) • ann x ψ

open scoped Real in
def q {L : ℕ} [NeZero L] (k : Site L) : Momentum :=
  (2 * π * (k.1.val / (L : ℝ)), 2 * π * (k.2.val / (L : ℝ)))

/-- In the hard-core sector the interaction vanishes. In the finite branch the
on-site coefficient in physical units is γu/2. -/
def FiniteModel : Prop :=
  ∀ (L N : ℕ) [NeZero L] (u : Repulsion) (γ : ℝ), 0 < γ →
    (u = .hard → N ≤ L^2) →
    (∃ ψ : Wave (Site L), State u N ψ ∧ ground u L N = form u ψ) ∧
    ∀ ψ : Wave (Site L), State u N ψ →
      ground u L N ≤ form u ψ ∧
      (∑ k, ‖ak k ψ‖ ^ 2) = N ∧
      γ * form u ψ = (∑ k, dispersion γ (q k) * ‖ak k ψ‖ ^ 2) +
        (γ * u.strength / 2) * ∑ m ∈ ψ.support,
          (∑ x, (m x : ℝ) * (m x - 1 : ℝ)) * ‖ψ m‖ ^ 2

/-- Convergence along all sequences of physical box sides and integer particle
numbers. At densities in (0,1) even hard-core feasibility holds on every tail. -/
def Bulk (u : Repulsion) (n e : ℝ) : Prop :=
  ∀ L N : ℕ → ℕ, Tendsto L atTop atTop →
    Tendsto (fun j => density (L j) (N j)) atTop (𝓝 n) →
    Tendsto (fun j => box u (L j) (N j)) atTop (𝓝 e)

def Thermodynamic : Prop :=
  ∀ (u : Repulsion) (n : ℝ), 0 < n → n < 1 → ∃! e, Bulk u n e

end Spec
end Moat
