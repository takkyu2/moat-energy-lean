module

public import Moat.FourLegSum

/-! # A symmetric four-leg moment can be charged to any leg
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
def legs (f : Site L → ℝ) (k l p q : Site L) := f k+f l+f p+f q
def moment (Q : Site L) (f : Site L → ℝ) (A : Array4 L ℝ) :=
  𝑽^3 * scan Q (fun k l p q => f k * A k l p q ^ 2)
def debt (Q : Site L) (f : Site L → ℝ) (A : Array4 L ℝ) :=
  𝑽^3 * scan Q (fun k l p q => legs f k l p q * A k l p q ^ 2)

omit [NeZero L] in
theorem legs_sym (f : Site L → ℝ) : Symm (legs f) := by
  refine ⟨?_,?_,?_⟩ <;> funext k l p q <;> simp only [ab,bc,cd,legs] <;> ring

theorem average (h : Symm A) (Q : Site L) (f : Site L → ℝ) :
    debt Q f A = 4 * moment Q f A := by
  have h₁ : scan Q (fun k l p q => f k * A k l p q ^ 2) =
      scan Q (fun k l p q => f l * A k l p q ^ 2) := by
    have he := scan_ab Q (fun k l p q => f k * A k l p q ^ 2)
    change scan Q (fun k l p q => f l * ab A k l p q ^ 2) = _ at he
    rw [h.1] at he; exact he.symm
  have h₂ : scan Q (fun k l p q => f l * A k l p q ^ 2) =
      scan Q (fun k l p q => f p * A k l p q ^ 2) := by
    have he := scan_bc Q (fun k l p q => f l * A k l p q ^ 2)
    change scan Q (fun k l p q => f p * bc A k l p q ^ 2) = _ at he
    rw [h.2.1] at he; exact he.symm
  have h₃ : scan Q (fun k l p q => f p * A k l p q ^ 2) =
      scan Q (fun k l p q => f q * A k l p q ^ 2) := by
    have he := scan_cd Q (fun k l p q => f p * A k l p q ^ 2)
    change scan Q (fun k l p q => f q * cd A k l p q ^ 2) = _ at he
    rw [h.2.2] at he; exact he.symm
  simp only [debt,moment,legs,add_mul,scan,sum_add_distrib] at *
  rw [←h₃,←h₂,←h₁]
  ring

end FourLeg
end Moat
