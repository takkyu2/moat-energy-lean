module

public import Moat.Sprig

/-! # Squared row bounds under permutations and addition
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Sprig
open Moat.Graft Moat.Bath
variable {X : Type} [Fintype X] {V : Pair X} {T : Triple X}
    {B R : ℕ} [NeZero B] {x y : Site B} {t n a b d g h v : ℝ}


open Moat.Quartet
variable {m : X → ℂ} {f : Pair X} {U : Triple X} {H J E S D C : ℝ}

theorem plus (a b : ℂ) : ‖a+b‖^2 ≤ 2*(‖a‖^2+‖b‖^2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans
    (by nlinarith only [sq_nonneg (‖a‖-‖b‖)])

theorem plus3 (a b c : ℂ) : ‖a+b+c‖^2 ≤ 4*(‖a‖^2+‖b‖^2+‖c‖^2) := by
  linarith only [plus (a+b) c,plus a b,sq_nonneg ‖c‖]

theorem nonneg (T : Triple X) : 0 ≤ cube T := by
  unfold cube square weight
  positivity

theorem add (T U : Triple X) : cube (T+U) ≤ 2*(cube T+cube U) := by
  unfold cube square weight
  simp only [Pi.add_apply,←sum_add_distrib,mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => plus _ _

theorem mul (c : ℂ) (T : Triple X) : cube (c • T) = ‖c‖^2*cube T := by
  simp only [cube,square,weight,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,mul_sum]

theorem neg (T : Triple X) : cube (-T) = cube T := by
  simp only [cube,square,weight,Pi.neg_apply,norm_neg]

theorem rotate (T : Triple X) : cube (orbit T) ≤ 12*cube T := by
  unfold cube square weight
  have e := sum_le_sum (s:=univ) fun j _ => sum_le_sum (s:=univ) fun k _ =>
    sum_le_sum (s:=univ) fun l _ => plus3 (T j k l) (T k j l) (T l j k)
  simp only [←mul_sum,sum_add_distrib] at e
  have e₁ : (∑ j, ∑ k, ∑ l, ‖T k j l‖^2) = ∑ k, ∑ j, ∑ l, ‖T k j l‖^2 := sum_comm
  have e₂ : (∑ j, ∑ k, ∑ l, ‖T l j k‖^2) = ∑ l, ∑ j, ∑ k, ‖T l j k‖^2 := by
    simp_rw [show ∀ j, (∑ k, ∑ l, ‖T l j k‖^2) = ∑ l, ∑ k, ‖T l j k‖^2 from fun _ => sum_comm]
    exact sum_comm
  rw [e₁,e₂] at e
  unfold orbit
  linarith only [e]

end Sprig
end Moat
