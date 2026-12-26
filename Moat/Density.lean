module

public import Moat.Model

/-! # Physical energy as a canonical limit
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Filter Topology
open scoped ComplexConjugate InnerProductSpace

/-- Use the canonical sequence with floor rounding as the reference.
`reduced_bulk` proves convergence to this value for every rounding. -/
def reduced (u : Repulsion) (n : ℝ) :=
  limUnder atTop (fun L : ℕ => box u L ⌊n * volume L⌋₊)

/-- Energy per site in physical units, γ > 0. -/
def energy (γ : ℝ) (u : Repulsion) (n : ℝ) := γ * reduced u n

end Moat
