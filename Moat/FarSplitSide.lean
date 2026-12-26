module

public import Moat.FourLegResult
public import Moat.SplitLegPrice

/-! # Two directions of scattering from one regular leg
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace FarSplit
open FourLeg Chords SplitLeg
variable {L : ℕ} [NeZero L] {Q P k l p q u v : Site L} {e : Bool}
    {t a b Y w h H D K C ε r ρ β Z : ℝ} {T U : Duet.Kernel L} {A B : Array4 L ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
set_option exponentiation.threshold 5000
def turn (e : Bool) (p : Site L) : Site L := if e then -p else p
def pole (L : ℕ) (e : Bool) := turn e (Duet.tip L)
def incoming (e : Bool) (v : Site L) := -turn e v
def step (e : Bool) (k : Site L) := |Scatter.horiz (turn e k)|
def prob (e : Bool) (C H h D : ℝ) (v k : Site L) :=
  Scatter.prob C H h D (incoming e v) (turn e k)

omit [NeZero L] in
theorem involution (e : Bool) (p : Site L) : turn e (turn e p) = p := by
  cases e <;> simp [turn]

theorem sum_turn (e : Bool) (f : Site L → ℝ) : (∑ k, f (turn e k)) = ∑ k, f k :=
  Equiv.sum_comp (Function.Involutive.toPerm (turn e) (involution e)) _

omit [NeZero L] in
theorem partner (e : Bool) (v k : Site L) :
    Weave.last 𝑺 (incoming e v) (turn e k) = turn e (pole L e + v - k) := by
  cases e <;> simp [incoming,pole,turn,Weave.last];abel

theorem height_turn (e : Bool) (p : Site L) : height (turn e p) = height p := by
  cases e <;> simp [turn,Offset.height_neg]

theorem height_pole (hL : 4 ∣ L) (e : Bool) : height (pole L e) = 0 :=
  (height_turn e 𝑺).trans (Offset.tip_height hL)

theorem axis_turn (e : Bool) (p : Site L) : Bristle.axis (turn e p) = Bristle.axis p := by
  cases e <;> simp [turn,Bristle.negative]

theorem gap_turn (e : Bool) (p : Site L) :
    gap (turn e p-𝑺) 0 = gap (p-pole L e) 0 := by
  cases e
  · rfl
  change gap (-p-𝑺) 0 = gap (p- -𝑺) 0
  rw [show -p-𝑺 = -(p- -𝑺) by abel,Cloud.gap_neg]

theorem jac (hL : 2 ∣ L) (v : Site L) : Scatter.jac v = Bristle.axis v := by
  rw [Scatter.jac,(Atlas.trig hL _).2];rfl

theorem incoming_jac (hL : 2 ∣ L) (e : Bool) (v : Site L) :
    Scatter.jac (incoming e v) = Bristle.axis v := by
  rw [incoming,jac hL,Bristle.negative,axis_turn]

theorem low (hL : 2 ∣ L) (e : Bool) (hv : regular a H v) :
    Scatter.Low (a/2) H (incoming e v) := by
  constructor
  · rw [incoming_jac hL];exact hv.1
  change height (-turn e v) ≤ H
  rw [Offset.height_neg,height_turn];exact hv.2

end FarSplit
end Moat
