module

public import Moat.WeaveDisjoint

/-! # Trace and kinetic cost of correcting the assigned tensor
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Weave
open Moat.Duet
variable {B : ℕ} [NeZero B] {Q p q r : Site B} {a b c d t n : ℝ}
    {f : Site B → ℝ} {A C P : Kernel B}

def dispersion (p : Site B) := Duet.band p ^ 2

def budget (Q : Site B) (A : Kernel B) := (volume B)^2 * price Q dispersion A

def charge (Q : Site B) (A : Kernel B) := Duet.second (Duet.lift Q A) / 2

def corrected (Q : Site B) (A C : Kernel B) := sweep Q (A-C)

theorem charge_eq (Q : Site B) (A : Kernel B) :
    charge Q A = (volume B)^2 * pay Q dispersion A / 2 := by
  simp only [charge,Duet.second,Duet.lift,pay,dispersion,last,mul_pow]

theorem Separated.exact (h : Separated Q A) : charge Q (sweep Q A) = budget Q A := by
  rw [charge_eq,h.pay_eq,budget]
  ring

theorem charge_le (Q : Site B) (A : Kernel B) : charge Q (sweep Q A) ≤ 6 * budget Q A := by
  rw [charge_eq,budget]
  have he := mul_le_mul_of_nonneg_left (pay_le Q A (w := dispersion) (fun p => sq_nonneg _))
    (sq_nonneg (volume B))
  linarith only [he]

theorem second_pay (Q : Site B) (A : Kernel B) :
    Duet.second A = (volume B)^2 * pay Q (fun _ => 1) A := by
  simp only [Duet.second,pay,one_mul]

theorem price_one (Q : Site B) (A : Kernel B) :
    (volume B)^2 * price Q (fun _ => 1) A = 3*Duet.second A := by
  rw [price,Duet.second,sum_comm]
  simp only [toll,←mul_sum]
  ring

theorem second_le (Q : Site B) (A : Kernel B) :
    Duet.second (sweep Q A) ≤ 36 * Duet.second A := by
  rw [second_pay Q]
  have he := mul_le_mul_of_nonneg_left (pay_le Q A (w := fun _ => 1) (fun _ => zero_le_one))
    (sq_nonneg (volume B))
  linarith only [he,price_one Q A]

theorem young (ha : 0 < a) (b c : ℝ) :
    (b-c)^2 ≤ (1+a)*b^2 + (1+1/a)*c^2 := by
  field_simp
  linarith only [sq_nonneg (a*b+c)]

theorem pay_sub (Q : Site B) (A C : Kernel B) {w : Site B → ℝ}
    (hw : ∀ p, 0 ≤ w p) (ha : 0 < a) :
    pay Q w (A-C) ≤ (1+a)*pay Q w A + (1+1/a)*pay Q w C := by
  simp only [pay,mul_sum,←sum_add_distrib,Pi.sub_apply]
  refine sum_le_sum fun q _ => sum_le_sum fun p _ => ?_
  exact (mul_le_mul_of_nonneg_left (young ha (A p q) (C p q)) (hw _)).trans_eq (by ring)

theorem corrected_budget (h : Separated Q A) (C : Kernel B) (ha : 0 < a) :
    charge Q (corrected Q A C) ≤ (1+a)*budget Q A + (1+1/a)*(6*budget Q C) := by
  rw [corrected,sub,←h.exact]
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (charge_le Q C) (by positivity : 0 ≤ 1+1/a)))
  rw [charge_eq,charge_eq,charge_eq]
  have he := mul_le_mul_of_nonneg_left (pay_sub Q (sweep Q A) (sweep Q C)
    (w := dispersion) (fun p => sq_nonneg _) ha) (sq_nonneg (volume B))
  linarith only [he]

theorem corrected_size (Q : Site B) (A C : Kernel B) :
    Duet.second (corrected Q A C) ≤ 72*(Duet.second A + Duet.second C) := by
  refine (second_le Q (A-C)).trans ?_
  rw [second_pay Q,second_pay Q A,second_pay Q C]
  have he := mul_le_mul_of_nonneg_left (pay_sub Q A C (w := fun _ => 1)
    (fun _ => zero_le_one) zero_lt_one) (sq_nonneg (volume B))
  linarith only [he]

end Weave
end Moat
