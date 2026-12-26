module

public import Moat.FourLegTrial
public import Moat.FourLegContact

/-! # Accounting for all twelve pair contractions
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
def row (Q : Site L) (A : Array4 L ℝ) (p q : Site L) :=
  face Q (six A) p q + face Q (six A) q p

theorem face_sub (Q : Site L) (A B : Array4 L ℝ) (p q : Site L) :
    face Q (A-B) p q = face Q A p q - face Q B p q := by
  simp only [face,Pi.sub_apply,sum_sub_distrib]

theorem row_odd (h : -Q = Q) (A : Array4 L ℝ) (T : Duet.Kernel L) :
    face Q (odd A) - minus T = minus (row Q A - T) := by
  funext p q
  rw [Pi.sub_apply,Pi.sub_apply,odd,mir,face_sub,face_reflect,h]
  simp only [minus,Duet.mirror,Pi.sub_apply,face_sym,row]
  ring

theorem row_even (h : -Q = Q) (A : Array4 L ℝ) (T : Duet.Kernel L) :
    face Q (even A) - plus T = plus (row Q A - T) := by
  funext p q
  rw [Pi.sub_apply,Pi.sub_apply,even,mir,face_add,face_reflect,h]
  simp only [plus,Duet.mirror,Pi.sub_apply,face_sym,row]
  ring

theorem contact (h : Duet.Axis Q) (t : ℝ) (A B : Array4 L ℝ) (T : Duet.Kernel L)
    (x : Site L) :
    square (trial Q t A B x x + (2*Duet.tone Q t x) • Duet.three Q T x) ≤
      4*t^2*(Duet.second (row (Q+Q) A - T) + Duet.second (row 0 B - T)) := by
  rw [trial,trace_eq h,row_odd h.2,row_even (show -(0:Site L) = 0 by simp)]
  exact (mul_le_mul_of_nonneg_left (add_le_add (second_sign _).1 (second_sign _).2)
    (by positivity : 0 ≤ t^2/4)).trans_eq (by ring)

theorem row_add (Q : Site L) (A B : Array4 L ℝ) : row Q (A+B) = row Q A + row Q B := by
  have he : six (A+B) = six A + six B := by
    funext k l p q
    simp only [six_apply,Pi.add_apply];ac_rfl
  funext p q
  rw [Pi.add_apply,Pi.add_apply,row,row,row,he,face_add,face_add];ring

theorem six_face (Q : Site L) (A : Array4 L ℝ) : face Q (six A) =
    face Q A + face Q (both A) + face Q (bc A) + face Q (back A) +
      face Q (across A) + face Q (along A) := by
  funext p q
  simp only [six,face_add,Pi.add_apply]

end FourLeg
end Moat
