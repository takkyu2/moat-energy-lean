module

public import Moat.OffsetBand

/-! # Comparison of the actual three-body mass and the limiting four-variable denominator
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Offset

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber Tiles Atlas Ribbon
variable {L : ℕ} [NeZero L] {K : Site L}
local notation "𝑽" => Moat.volume L
variable {α B ρ : ℝ} {f : Site L → ℝ}
set_option exponentiation.threshold 5000

open Chords
open Shear hiding Arc
open Drift hiding step radial
variable {u : ℝ × ℝ} {q k : Momentum} {a b c d r m : ℝ}

variable {G : Momentum → ℝ → ℝ} {H : ℝ × ℝ → ℝ} {o : Bool}

variable {j i P : Site L} {D v : Momentum} {U : Momentum × ℝ × ℝ}
variable {W : Site L → Site L → ℝ}

def price (w : ℝ) (K : Site L) := radialIndex w K ^ 2 + cost (momentum K)
def energy (w : ℝ) (j P : Site L) :=
  price w P + price w (other P j) + price w (Duet.tip L+j)

omit [NeZero L] in
theorem energy_eq (hw : 0 < w) (j P : Site L) :
    TripleSquare.legs (Duet.tip L) (TripleSquare.dispersion (Tiles.mass w)) P (other P j) =
      w^2 * energy w j P := by
  rw [TripleSquare.legs,show Duet.tip L - P - other P j = Duet.tip L + j by unfold other;abel]
  simp only [energy,price,TripleSquare.dispersion,Tiles.mass,radial_eq_band hw]
  ring

omit [NeZero L] in
theorem price_nonneg (w : ℝ) (K : Site L) : 0 ≤ price w K := by
  unfold price cost J; positivity

omit [NeZero L] in
theorem energy_lower (w : ℝ) (j P : Site L) : price w P ≤ energy w j P :=
  (le_add_of_nonneg_right (price_nonneg w (other P j))).trans
    (le_add_of_nonneg_right (price_nonneg _ _))

variable (h : Both x L α B w e u D P j)
include h

theorem Both.lower_grid : x ≤ energy w j P :=
  (Gauge.cell_pair h.toHit).den_left.trans (energy_lower w j P)

theorem Both.lower_limit : x ≤ a₁ D (arc e u.1) u.2 := by
  unfold a₁ a₀
  linarith only [(Gauge.cell_pair h.toHit).right,h.pos,sq_nonneg D.1,sq_nonneg u.2,
    sq_nonneg (moved D (arc e u.1) u.2)]

theorem Both.energies (hL : 4 ∣ L) :
    |energy w j P - a₁ D (arc e u.1) u.2| ≤ x^26 := by
  have hh := Gauge.cell_pair h.toHit
  have hc : 0 ≤ cost (momentum (Duet.tip L+j)) := by unfold cost J; positivity
  rw [energy,price,price,price,a₁,a₀,abs_le]
  constructor <;> linarith only [abs_le.mp hh.den_diff,abs_le.mp (h.tip_sq hL),
    h.tip_cost hL,hc,abs_le.mp h.partner_cost,abs_le.mp h.partner_sq,
    h.mono (i:=27) (j:=33),h.mono (i:=27) (j:=792),h.mono (i:=27) (j:=318),
    h.mono (i:=27) (j:=32),h.drop (i:=26) (j:=27) (C:=5)]

end Offset
end Moat
