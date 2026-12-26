module

public import Moat.FourLegSum

/-! # The six diagonal assignments and the twenty-four ordered ones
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
def ac (F : Array4 L R) := bc (ab (bc F))
def bd (F : Array4 L R) := cd (bc (cd F))
def both (F : Array4 L R) := ac (bd F)
def back (F : Array4 L R) := both (bc F)
def across (F : Array4 L R) := bc (ab F)
def along (F : Array4 L R) := bc (cd F)

def six (F : Array4 L R) := F + both F + bc F + back F + across F + along F
def pair (F : Array4 L R) := F + ab F
def ends (F : Array4 L R) := F + cd F
def sym (F : Array4 L R) := ends (pair (six F))

theorem scan_sym (Q : Site L) (F : Array4 L ℝ) : scan Q (sym F) = 24 * scan Q F := by
  simp only [sym,ends,pair,six,back,both,ac,bd,across,along,scan_add,scan_ab,scan_bc,scan_cd]
  ring

omit [NeZero L] in
theorem pair_apply (F : Array4 L R) (k l p q : Site L) :
    pair F k l p q = F k l p q + F l k p q := rfl

omit [NeZero L] in
theorem six_apply (F : Array4 L R) (k l p q : Site L) :
    six F k l p q = F k l p q + F p q k l + F k p l q + F p k q l + F p k l q + F k p q l := rfl

omit [NeZero L] in
theorem symm (F : Array4 L ℝ) : Symm (sym F) := by
  refine ⟨?_,?_,?_⟩ <;> funext k l p q <;>
    simp only [ab,bc,cd,sym,ends,Pi.add_apply,pair_apply,six_apply] <;> ac_rfl

end FourLeg
end Moat
