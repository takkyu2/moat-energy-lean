module

public import Moat.LZSecond

/-! # The exact pointwise four-leg minimization in (ME4)
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Transfer

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open scoped ContDiff
open LZ

def optimal (D q : Momentum) (t d : ℝ) :=
  2 * cost q * (Zsum D q t + d) / a₁ D q t

def price (D q : Momentum) (t : ℝ) := 1 / a₀ D q t + 1 / (2*cost q)

def raw (D q : Momentum) (t d b : ℝ) :=
  ((Zsum D q t + d - b)^2 - ((Z q t)^2 + (Z q (moved D q t))^2)) / a₀ D q t +
    b^2 / (2*cost q)

theorem me4 (D q : Momentum) (t d b : ℝ) :
    raw D q t d b = 2 * Z q t * Z q (moved D q t) / a₀ D q t +
      (((Zsum D q t + d - b)^2 - (Zsum D q t)^2) / a₀ D q t + b^2 / (2*cost q)) := by
  unfold raw Zsum
  ring

variable {D q : Momentum} {t : ℝ}

theorem complete (hc : 0 < cost q) (ha : 0 < a₀ D q t) (d b : ℝ) :
    raw D q t d b = difference D q t d + price D q t * (b - optimal D q t d)^2 := by
  have hp := a₁_pos D hc t
  rw [raw,difference,price,optimal]
  field_simp
  rw [a₁]
  ring

theorem minimize (hc : 0 < cost q) (ha : 0 < a₀ D q t) (d b : ℝ) :
    raw D q t d (optimal D q t d) = difference D q t d ∧
      difference D q t d ≤ raw D q t d b := by
  rw [complete hc ha,complete hc ha,sub_self]
  refine ⟨by ring,le_add_of_nonneg_right ?_⟩
  unfold price
  positivity

end Transfer
end Moat
