module

public import Moat.FourLegWeighted
public import Moat.FourLegFace

/-! # Simultaneous reflection in the four momenta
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
def reflect (A : Array4 L ℝ) : Array4 L ℝ := fun k l p q => A (-k) (-l) (-p) (-q)
def mir (A : Array4 L ℝ) : Array4 L ℝ := reflect (sym A)
omit [NeZero L] in
theorem reflect_sym (A : Array4 L ℝ) : reflect (sym A) = sym (reflect A) := by
  funext k l p q
  simp only [reflect,sym,ends,cd,Pi.add_apply,pair_apply,six_apply]

omit [NeZero L] in
theorem rest_neg (Q l p q : Site L) : -rest Q l p q = rest (-Q) (-l) (-p) (-q) := by
  unfold rest;abel

theorem face_reflect (Q : Site L) (A : Array4 L ℝ) :
    face Q (reflect A) = Duet.mirror (face (-Q) A) := by
  funext p q
  refine Fintype.sum_equiv (Equiv.neg (Site L)) _ _ fun l => ?_
  simp only [reflect,rest_neg,Equiv.neg_apply]

theorem scan_reflect (Q : Site L) (A : Array4 L ℝ) : scan Q (reflect A) = scan (-Q) A := by
  refine Fintype.sum_equiv (Equiv.neg (Site L)) _ _ fun q =>
    Fintype.sum_equiv (Equiv.neg (Site L)) _ _ fun p =>
      Fintype.sum_equiv (Equiv.neg (Site L)) _ _ fun l => ?_
  simp only [reflect,rest_neg,Equiv.neg_apply]

theorem moment_reflect (Q : Site L) (hf : ∀ k, f (-k) = f k) (A : Array4 L ℝ) :
    moment Q f (reflect A) = moment (-Q) f A := by
  rw [moment,moment,←scan_reflect Q]
  unfold reflect
  simp only [hf]

end FourLeg
end Moat
