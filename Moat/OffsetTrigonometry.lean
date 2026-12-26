module

public import Moat.OffsetArea

/-! # Periodic representatives for a carrier and the reflected outgoing leg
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

theorem neg_rep {p : Momentum} (h : Represents P p) : Represents (-P) (-p) := by
  have h₀ : Represents (0 : Site L) (0 : Momentum) := by
    simp [Represents,Chords.c,Chords.s,angle]
  simpa using h₀.sub h

theorem add_rep {p : Momentum} (h : Represents P p) (hj : Represents j v) :
    Represents (P+j) (p+v) := by
  simpa only [sub_neg_eq_add] using h.sub (neg_rep hj)

def other (P j : Site L) := -(P+j)

theorem other_rep (P j : Site L) : Represents (other P j) (-(land P + land j)) :=
  neg_rep (add_rep (actual_rep P) (actual_rep j))

theorem other_band (P j : Site L) : Duet.band (other P j) = g (land P + land j) := by
  rw [←(other_rep P j).band]
  simp only [g,Prod.fst_neg,Prod.snd_neg,cos_neg]

theorem other_cost (P j : Site L) : cost (momentum (other P j)) = cost (land P + land j) := by
  rw [←(other_rep P j).mass]
  simp only [cost,J,Prod.snd_neg,sin_neg,abs_neg]

theorem carrier_rep (hL : 4 ∣ L) (j : Site L) :
    Represents (Duet.tip L+j) (Q+land j) := add_rep (Tiles.tip hL) (actual_rep j)

omit [NeZero L] in
theorem jac_rep {p : Momentum} (h : Represents P p) (o : Bool) :
    jac o P = if o then |sin p.1| else |sin p.2| := by
  cases o
  · change |Chords.s P.2| = |sin p.2|
    rw [h.2.2]
  change |Chords.s P.1| = |sin p.1|
  rw [h.1.2]

theorem jac_move (P j : Site L) (o : Bool) :
    |jac o (other P j) - jac o P| ≤ ‖land j‖ := by
  rw [jac_rep (other_rep P j),jac_rep (actual_rep P)]
  simp only [Prod.fst_neg,Prod.snd_neg,sin_neg,abs_neg]
  split
  · exact (abs_abs_sub_abs_le ..).trans ((abs_sin_sub_sin_le ..).trans
      (by rw [Prod.fst_add,add_sub_cancel_left];exact dx_le _))
  exact (abs_abs_sub_abs_le ..).trans ((abs_sin_sub_sin_le ..).trans
    (by rw [Prod.snd_add,add_sub_cancel_left];exact dy_le _))

theorem tip_g : g Q = 0 := by simp [g,Q]
theorem tip_cost : cost Q = 0 := by simp [cost,J,Q]
theorem tip_shift (D : Momentum) : LZ.shift D Q = -D.1 := by simp [LZ.shift,Q,grad]

end Offset
end Moat
