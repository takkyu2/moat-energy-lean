module

public import Moat.OffsetEnergy
public import Moat.OffsetPolynomial
public import Moat.OffsetProfile

/-! # The exchange, profile, and mixed terms in a common numerator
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

variable {d : Momentum → ℝ}

def value (w : ℝ) (P : Site L) := Z (momentum P) (radialIndex w P)
def numerator (w : ℝ) (d : Momentum → ℝ) (j P : Site L) :=
  mix (value w P) (value w (other P j)) (d (location w j))

theorem response_bound (hc : 0 < cost q) (t : ℝ) : |Z q t| ≤ 1 := by
  rw [Z,abs_of_pos (radial_pos hc _)]
  exact radial_le_one hc _

variable (h : Both x L α B w e u D P j)
include h

theorem Both.left_value : |value w P| ≤ 1 :=
  response_bound (h.pos.trans_le (Gauge.cell_pair h.toHit).left) _

theorem Both.right_value : |value w (other P j)| ≤ 1 :=
  response_bound (h.pos.trans_le h.other_cost_lower) _

theorem Both.num_bound (hd : Tame (1/x) d) :
    |numerator w d j P| ≤ 1/x^3 :=
  mix_bound h.toSmall h.left_value h.right_value (hd.bound _)

theorem Both.num_diff (hd : Tame (1/x) d) :
    |numerator w d j P -
      mix (Z (arc e u.1) u.2) (Z (arc e u.1) (moved D (arc e u.1) u.2)) (d D)| ≤ x^24 := by
  have hx := h.pos
  have hc := cost_inside e u.1 h.base
  refine mix_diff h.toSmall h.left_value (response_bound hc _) h.right_value (response_bound hc _)
    (hd.bound _) (hd.bound _) ((Gauge.cell_pair h.toHit).rad.trans h.mono) h.partner_response ?_
  refine (hd.change _ _).trans
    ((mul_le_mul_of_nonneg_left (close h.toScale h.offset) (by positivity : 0 ≤ 1/x)).trans ?_)
  rw [show 1/x*x^36 = x^35 by field_simp]
  exact h.mono

theorem Both.amount (hd : Tame (1/x) d) :
    |numerator w d j P/energy w j P| ≤ 1/x^4 := by
  have hx := h.pos
  rw [abs_div,abs_of_pos (hx.trans_le h.lower_grid)]
  exact (div_le_div₀ (by positivity) (h.num_bound hd) hx h.lower_grid).trans_eq (by field_simp)

theorem Both.cost_change (hL : 4 ∣ L) (hd : Tame (1/x) d) :
    |numerator w d j P/energy w j P - Balance.mixed D (arc e u.1) u.2 (d D)| ≤ x^20 := by
  have hx := h.pos
  unfold Balance.mixed Zsum
  refine (Gauge.fraction hx h.lower_grid h.lower_limit _ _).trans ?_
  refine (add_le_add (div_le_div_of_nonneg_right (h.num_diff hd) hx.le)
    (div_le_div_of_nonneg_right (mul_le_mul (h.num_bound hd) (h.energies hL)
      (abs_nonneg _) (by positivity)) (sq_nonneg _))).trans ?_
  rw [show x^24/x=x^23 by field_simp,show 1/x^3*x^26/x^2=x^21 by field_simp]
  linarith only [h.mono (i:=21) (j:=23),h.drop (i:=20) (j:=21) (C:=2)]

end Offset
end Moat
