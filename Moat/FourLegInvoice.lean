module

public import Moat.FourLegTrial
public import Moat.FourLegYoung

/-! # Sharp cost for ordered legs with an unrestricted secondary correction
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
def quote (Q : Site L) (ε : ℝ) (f : Site L → ℝ) (A F : Array4 L ℝ) :=
  (1+ε)*debt Q f A + 48*(1+1/ε)*debt Q f F

theorem invoice (hf : ∀ k, 0 ≤ f k) (hn : ∀ k, f (-k) = f k)
    (hq : -Q = Q) (ha : ordered A) (he : 0 < ε) (F : Array4 L ℝ) :
    moment Q f (odd (A+F)) ≤ 12 * quote Q ε f A F ∧
    moment Q f (even (A+F)) ≤ 12 * quote Q ε f A F := by
  obtain ⟨u,v⟩ := double hn hq ha
  obtain ⟨w,z⟩ := reflect_bound hf hn hq F
  have h : 0 ≤ 1 + 1/ε := by positivity
  unfold odd even quote
  rw [sym_add,mir_add,show sym A + sym F - (mir A + mir F) =
    (sym A-mir A)+(sym F-mir F) by abel,
    show sym A + sym F + (mir A + mir F) = (sym A+mir A)+(sym F+mir F) by abel]
  constructor
  · refine (combine hf he Q _ _).trans ?_
    rw [u]
    linarith only [mul_le_mul_of_nonneg_left w h]
  refine (combine hf he Q _ _).trans ?_
  rw [v]
  linarith only [mul_le_mul_of_nonneg_left z h]

theorem estimate (h : Duet.Axis Q) (hf : ∀ k, 0 ≤ f k) (hn : ∀ k, f (-k) = f k)
    (ha : ordered A) (hb : ordered B) (he : 0 < ε) (t : ℝ) (F G : Array4 L ℝ) :
    price Q t f (odd (A+F)) (even (B+G))/6 ≤
      t^2/2*(quote (Q+Q) ε f A F + quote 0 ε f B G) := by
  have h₁ := (invoice hf hn h.2 ha he F).1
  have h₂ := (invoice hf hn (show -(0:Site L) = 0 by simp) hb he G).2
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (by positivity : 0 ≤ t^2/4)) (by norm_num : (0:ℝ) ≤ 6)).trans_eq (by ring)

end FourLeg
end Moat
