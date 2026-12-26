module

public import Moat.FourLegShuffle
public import Moat.FourLegWave

/-! # Exchange and contraction of two Fourier legs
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
theorem face_ab (Q : Site L) (A : Array4 L ℝ) : face Q (ab A) = face Q A := by
  funext p q
  refine Fintype.sum_equiv (Equiv.subLeft (Q-p-q)) _ _ fun l => ?_
  change A l (rest Q l p q) p q = A (rest Q (rest Q l p q) p q) (rest Q l p q) p q
  rw [rest_swap]

theorem face_cd (Q : Site L) (A : Array4 L ℝ) (p q : Site L) :
    face Q (cd A) p q = face Q A q p := by
  exact sum_congr rfl fun l _ => by
    change A (rest Q l p q) l q p = A (rest Q l q p) l q p
    rw [show rest Q l p q = rest Q l q p by unfold rest;abel]

theorem face_add (Q : Site L) (A B : Array4 L ℝ) (p q : Site L) :
    face Q (A+B) p q = face Q A p q + face Q B p q := by
  simp only [face,Pi.add_apply,sum_add_distrib]

theorem face_sym (Q : Site L) (A : Array4 L ℝ) (p q : Site L) :
    face Q (sym A) p q = 2*(face Q (six A) p q + face Q (six A) q p) := by
  rw [sym,ends,face_add,face_cd,pair,face_add,face_add,face_ab]
  ring

theorem face_alt (Q : Site L) (A : Array4 L ℝ) (p q : Site L) :
    face Q A p q = ∑ k, A k (rest Q k p q) p q := by
  rw [←face_ab]
  rfl

end FourLeg
end Moat
