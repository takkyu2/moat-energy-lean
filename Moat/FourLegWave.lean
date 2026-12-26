module

public import Moat.FourLegSum
public import Moat.FourLegCanvas

/-! # A single translation mode and its contractions
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace FourLeg
open Graft
variable {L : ℕ} [NeZero L] {Q P k l p q x y z u : Site L}
    {t a b c d ε : ℝ} {T U : Duet.Kernel L} {f : Site L → ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
variable {A B F G : Array4 L ℝ} {V W : Array4 L ℂ}
variable {R : Type} [AddCommMonoid R]
def atom (Q : Site L) (A : Array4 L ℝ) (x l p q : Site L) : ℂ :=
  (A (rest Q l p q) l p q : ℂ) * phase (rest Q l p q) x
def wave (Q : Site L) (A : Array4 L ℝ) (x : Site L) := paint (atom Q A x)
def face (Q : Site L) (A : Array4 L ℝ) (p q : Site L) : ℝ :=
  ∑ l, A (rest Q l p q) l p q
def push (A : Array4 L ℝ) (k l p q : Site L) := Duet.band k * A k l p q

theorem wave_eq (Q : Site L) (A : Array4 L ℝ) (x y z u : Site L) :
    wave Q A x y z u =
      scan Q (fun k l p q => (A k l p q : ℂ) * phase k x * phase l y * phase p z * phase q u) := by
  simp only [wave,paint,Duet.canvas,Duet.spread,atom,mul_sum,scan]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem wave_move (Q : Site L) (A : Array4 L ℝ) (x : Site L) :
    stencil (wave Q A) x = wave Q (push A) x := by
  change stencil (fun y => paint (atom Q A y)) x = paint _
  rw [paint_stencil]
  apply congrArg paint
  funext l p q
  change stencil (fun x => (A (rest Q l p q) l p q : ℂ) * phase (rest Q l p q) x) x =
    (↑(Duet.band (rest Q l p q) * A (rest Q l p q) l p q)) * phase (rest Q l p q) x
  rw [Duet.pure,Complex.ofReal_mul]
  ring

theorem wave_face (Q : Site L) (A : Array4 L ℝ) (x : Site L) :
    wave Q A x x = Duet.wing Q (face Q A) x := by
  funext z u
  rw [wave_eq]
  simp only [Duet.wing,Duet.canvas,Duet.spread,Duet.amplitude,face,Complex.ofReal_sum,
    mul_sum,sum_mul,scan]
  refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => sum_congr rfl fun l _ => ?_
  rw [mul_assoc (↑(A _ _ _ _)) (phase _ _),←Duet.add_left,
    show rest Q l p q+l=Q-p-q by unfold rest;abel]
  ring

end FourLeg
end Moat
