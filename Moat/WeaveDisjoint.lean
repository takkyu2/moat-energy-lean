module

public import Moat.WeavePay

/-! # An exclusive ordering of the low, tip and reflected legs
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

def Separated (Q : Site B) (A : Kernel B) : Prop :=
  ∀ p q, A p q ≠ 0 →
    A q p = 0 ∧ A p (last Q p q) = 0 ∧ A (last Q p q) p = 0 ∧
    A q (last Q p q) = 0 ∧ A (last Q p q) q = 0

omit [NeZero B] in
theorem separate {low near : Site B → Prop}
    (h : ∀ p q, A p q ≠ 0 → low p ∧ ¬near p ∧ near q ∧
       ¬low (last Q p q) ∧ ¬near (last Q p q)) : Separated Q A := by
  intro p q hp
  obtain ⟨_,_,hn,hr,hs⟩ := h p q hp
  exact ⟨by_contra fun hx => (h _ _ hx).2.1 hn,
    by_contra fun hx => hs (h _ _ hx).2.2.1, by_contra fun hx => hr (h _ _ hx).1,
    by_contra fun hx => (h _ _ hx).2.1 hn, by_contra fun hx => hr (h _ _ hx).1⟩

omit [NeZero B] in
theorem weighted (Q : Site B) (A C : Kernel B) (p q : Site B) :
    sweep Q A p q * sweep Q C p q =
      sweep Q (fun i j => A i j * sweep Q C i j) p q := by
  have he (i j) : sweep Q C i j = sweep Q C j i := (symmetric Q C).1 i j
  have hf (i j) : sweep Q C i j = sweep Q C (last Q i j) j := (symmetric Q C).2 i j
  have ha : sweep Q C p (last Q p q) = sweep Q C p q := by
    rw [he,swap Q p q,←hf,he q p]
  have hb : sweep Q C q (last Q p q) = sweep Q C p q := by rw [he,←hf]
  conv => rhs; rw [sweep]
  simp only [←hf p q,he (last Q p q) p,ha,hb,he q p]
  rw [sweep]
  ring

omit [NeZero B] in
theorem Separated.square (h : Separated Q A) (p q : Site B) :
    (sweep Q A p q)^2 = sweep Q (fun i j => A i j ^ 2) p q := by
  rw [sq,weighted]
  suffices (fun i j => A i j * sweep Q A i j) = fun i j => A i j ^ 2 by rw [this]
  funext i j
  by_cases hh : A i j = 0
  · simp [hh]
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h i j hh
  simp [sweep,h₁,h₂,h₃,h₄,h₅,sq]

theorem Separated.pay_eq (h : Separated Q A) (w : Site B → ℝ) :
    pay Q w (sweep Q A) = 2 * price Q w A := by
  simp only [pay,h.square,trace_sweep,price]

omit [NeZero B] in
theorem crude (Q : Site B) (A : Kernel B) (p q : Site B) :
    (sweep Q A p q)^2 ≤ 6 * sweep Q (fun i j => A i j ^ 2) p q := by
  let r := last Q p q
  have ht (a b c d e f : ℝ) : (a+b+c+d+e+f)^2 ≤ 6*(a^2+b^2+c^2+d^2+e^2+f^2) := by
    linarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),sq_nonneg (a-e),
      sq_nonneg (a-f),sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (b-e),sq_nonneg (b-f),
      sq_nonneg (c-d),sq_nonneg (c-e),sq_nonneg (c-f),sq_nonneg (d-e),sq_nonneg (d-f),
      sq_nonneg (e-f)]
  exact ht (A p q) (A q p) (A p r) (A r p) (A q r) (A r q)

theorem pay_le (Q : Site B) (A : Kernel B) {w : Site B → ℝ} (hw : ∀ p, 0 ≤ w p) :
    pay Q w (sweep Q A) ≤ 12 * price Q w A := by
  unfold pay
  refine (sum_le_sum fun q _ => sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_left (crude Q A p q) (hw (last Q p q))).trans_eq ?_
  simp only [mul_left_comm (w _) 6,←mul_sum,trace_sweep,price]
  ring

end Weave
end Moat
