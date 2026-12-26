module

public import Moat.FourLegRough
public import Moat.FourLegCharge

/-! # Combining a main placement and a small correction at arbitrary relative precision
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
theorem young (he : 0 < ε) (x y : ℝ) :
    (x+y)^2 ≤ (1+ε)*x^2 + (1+1/ε)*y^2 := by
  field_simp
  linarith only [sq_nonneg (ε*x-y)]

theorem combine (hf : ∀ k, 0 ≤ f k) (he : 0 < ε) (Q : Site L) (A B : Array4 L ℝ) :
    moment Q f (A+B) ≤ (1+ε)*moment Q f A + (1+1/ε)*moment Q f B := by
  simp only [moment,scan,mul_sum,←sum_add_distrib,Pi.add_apply]
  refine sum_le_sum fun q _ => sum_le_sum fun p _ => sum_le_sum fun l _ => ?_
  let k := rest Q l p q
  have hv := volume_pos L
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (young he (A k l p q) (B k l p q)) (hf k))
    (by positivity : 0 ≤ 𝑽^3)).trans_eq (by unfold k;ring)

theorem reflect_bound (hf : ∀ k, 0 ≤ f k) (hn : ∀ k, f (-k) = f k)
    (h : -Q = Q) (A : Array4 L ℝ) :
    moment Q f (sym A - mir A) ≤ 576 * debt Q f A ∧
    moment Q f (sym A + mir A) ≤ 576 * debt Q f A := by
  have hh : moment Q f (mir A) = moment Q f (sym A) := by rw [mir,moment_reflect Q hn,h]
  have hx : moment Q f (-mir A) = moment Q f (mir A) := by
    simp only [moment,Pi.neg_apply,neg_sq]
  have hr := rough Q A hf
  have h₁ := combine hf zero_lt_one Q (sym A) (-mir A)
  have h₂ := combine hf zero_lt_one Q (sym A) (mir A)
  rw [hx,hh] at h₁
  rw [hh] at h₂
  rw [sub_eq_add_neg]
  constructor <;> linarith only [h₁,h₂,hr]

omit [NeZero L] in
theorem sym_add (A B : Array4 L ℝ) : sym (A+B) = sym A + sym B := by
  funext k l p q
  simp only [sym,ends,cd,Pi.add_apply,pair_apply,six_apply]
  ac_rfl

omit [NeZero L] in
theorem mir_add (A B : Array4 L ℝ) : mir (A+B) = mir A + mir B := by
  rw [mir,sym_add];rfl

end FourLeg
end Moat
