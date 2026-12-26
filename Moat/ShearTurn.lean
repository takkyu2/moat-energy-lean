module

public import Moat.ShearUniform
public import Moat.SideTurn

/-! # Rotation and perturbation of the total momentum in the transverse estimate
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Shear
open Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L}
    {x y a b c d t e δ u v : ℝ}

open Moat.Chords
variable {k q l p z : Site L} {r h α β η : ℝ}

variable {B H T : ℝ}

open Moat.Trio

open Ascent
variable {w C : ℝ}


def turn (o : Bool) (k : Site L) := if o then Side.turn L k else k
def jac (o : Bool) (l : Site L) := |s (turn o l).2|

omit [NeZero L] in
theorem turn_add (o : Bool) (k q : Site L) :
    turn o (k+q) = turn o k + turn o q := by cases o <;> rfl

omit [NeZero L] in
theorem turn_height (o : Bool) (k : Site L) :
    height (turn o k) = height k := by
  cases o
  · rfl
  exact congrArg abs (Side.turn_g k)

omit [NeZero L] in
theorem turn_gap (o : Bool) (k q : Site L) :
    gap (turn o k) (turn o q) = gap k q := by
  cases o
  · rfl
  exact add_comm (stepDist k.2 q.2) (stepDist k.1 q.1)

theorem turn_sum (δ : ℝ) (o : Bool) (P : Site L) :
    pairSum δ (turn o P) = pairSum δ P := by
  cases o
  · rfl
  rw [pairSum,pairSum]
  congr 1
  symm
  apply Fintype.sum_equiv (Side.turn L)
  intro q
  change Trio.inverse δ P q = Trio.inverse δ (turn true P) (turn true q)
  rw [Trio.inverse,Trio.inverse,turn_height,
    show turn true P - turn true q = turn true (P-q) from rfl,turn_height]

omit [NeZero L] in
theorem perturb (o : Bool) (k q : Site L) :
    jac o q ≤ jac o k + gap q k ∧
    |Chords.c (turn o q).1| ≤ |Chords.c (turn o k).1| + gap q k := by
  rw [jac,jac,←turn_gap o,gap,stepDist,stepDist]
  constructor <;> linarith only [
    abs_sub_abs_le_abs_sub (s (turn o q).2) (s (turn o k).2),
    abs_sub_abs_le_abs_sub (Chords.c (turn o q).1) (Chords.c (turn o k).1),
    abs_nonneg (Chords.c (turn o q).1 - Chords.c (turn o k).1),
    abs_nonneg (s (turn o q).1 - s (turn o k).1),
    abs_nonneg (Chords.c (turn o q).2 - Chords.c (turn o k).2),
    abs_nonneg (s (turn o q).2 - s (turn o k).2)]

end Shear
end Moat
