module

public import Moat.FourLegMarks
public import Moat.FourLegReflect

/-! # Energy identities for an assignment and its reflected image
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
def ordered (A : Array4 L ℝ) : Prop :=
  ∃ m, marked m A ∧ ∀ k l p q, reflect A k l p q ≠ 0 → m p = 5

theorem double (hf : ∀ k, f (-k) = f k) (h : -Q = Q)
    (ha : ordered A) :
    moment Q f (sym A - mir A) = 12 * debt Q f A ∧
    moment Q f (sym A + mir A) = 12 * debt Q f A := by
  obtain ⟨m,hm,he⟩ := ha
  have ht (k l p q : Site L) : sym A k l p q * mir A k l p q = 0 := by
    rw [mir,reflect_sym];exact incompatible hm he _ _ _ _
  have hh : moment Q f (sym A) + moment Q f (mir A) = 12 * debt Q f A := by
    rw [mir,moment_reflect Q hf,h,moment_of_sym Q f (squares hm)]
    ring
  rw [←hh]
  simp only [moment,scan,Pi.add_apply,Pi.sub_apply,←mul_add,←sum_add_distrib]
  constructor
  · apply congrArg ((𝑽^3) * ·)
    exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => sum_congr rfl fun l _ => by
      rw [sub_sq, mul_assoc 2,ht];ring
  apply congrArg ((𝑽^3) * ·)
  exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => sum_congr rfl fun l _ => by
    rw [add_sq,mul_assoc 2,ht];ring

end FourLeg
end Moat
