module

public import Moat.WeaveAssign

/-! # Cost of the smoothed column, and pointwise control of the third marginal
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

variable {b w : Site B → ℝ} {m : ℝ}

theorem prob_sq (hb : ∀ p, 0 ≤ b p) (hb' : ∑ p, b p = 1) (hm : ∀ p, b p ≤ m) :
    ∑ p, b p ^ 2 ≤ m := by
  simp_rw [sq]
  refine (sum_le_sum (s := univ) fun p _ => mul_le_mul_of_nonneg_right (hm p) (hb p)).trans_eq ?_
  rw [←mul_sum,hb',mul_one]

theorem spread_size (hb : ∀ p, 0 ≤ b p) (hb' : ∑ p, b p = 1) (hm : ∀ p, b p ≤ m)
    (A : Kernel B) :
    Duet.second (spread b A) ≤ volume B*m * moment (fun _ => 1) (col A) := by
  rw [Duet.second,moment]
  simp only [spread,mul_pow,←sum_mul,←mul_sum,one_mul]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (prob_sq hb hb' hm) (sum_nonneg fun _ _ => sq_nonneg _))
    (sq_nonneg _)).trans_eq (by ring)

theorem spread_cost (hb : ∀ p, 0 ≤ b p) (hb' : ∑ p, b p = 1) (hm : ∀ p, b p ≤ m)
    (hw : ∀ k, 0 ≤ w k)
    (hc : ∀ p k, b p ≠ 0 → col A k ≠ 0 → toll Q dispersion p k ≤ w k) :
    budget Q (spread b A) ≤ volume B*m * moment w (col A) := by
  have he (p k : Site B) :
      toll Q dispersion p k * spread b A p k ^ 2 ≤ b p ^ 2 * (w k * col A k ^ 2) := by
    rw [spread]
    by_cases hp : b p = 0
    · simp [hp]
    by_cases hk : col A k = 0
    · simp [hk]
    exact (mul_le_mul_of_nonneg_right (hc p k hp hk) (sq_nonneg _)).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun p _ =>
    sum_le_sum (s := univ) fun k _ => he p k) (sq_nonneg (volume B))).trans ?_
  simp only [←mul_sum,←sum_mul,moment]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (prob_sq hb hb' hm)
    (sum_nonneg fun k _ => mul_nonneg (hw k) (sq_nonneg _))) (sq_nonneg _)).trans_eq ?_
  ring

theorem tail_assign {u v : ZMod B → ℝ} (ht : 0 ≤ t) (hf : ∀ p, 0 ≤ f p)
    (hv : ∀ i, 0 ≤ v i) (hu : ∀ i, (∑ j, f (i,j)) ≤ u i)
    (hp : ∀ p k, f p ≠ 0 → P p k ≤ v k.1) (Q q : Site B) :
    tail Q (assign t f P) q ≤ t * ∑ i, u i * v (Q.1-i-q.1) := by
  rw [tail,Fintype.sum_prod_type,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have he (j : ZMod B) :
      assign t f P (i,j) (last Q (i,j) q) ≤ t * f (i,j) * v (Q.1-i-q.1) := by
    rw [assign]
    by_cases hh : f (i,j) = 0
    · simp [hh]
    exact mul_le_mul_of_nonneg_left (hp (i,j) _ hh) (mul_nonneg ht (hf _))
  refine (sum_le_sum fun j _ => he j).trans ?_
  rw [←sum_mul,←mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hu i) (hv _)) ht

theorem tail_bound {v : ZMod B → ℝ} (ht : 0 ≤ t) (hf : ∀ p, 0 ≤ f p)
    (hv : ∀ i, 0 ≤ v i) (hu : ∀ i, (∑ j, f (i,j)) ≤ a*t^2)
    (hp : ∀ p k, f p ≠ 0 → P p k ≤ v k.1)
    (hm : a * ∑ i, v i ≤ m) (Q q : Site B) :
    tail Q (assign t f P) q ≤ m*t^3 := by
  have he : ∑ i, v (Q.1-i-q.1) = ∑ i, v i := by
    refine Fintype.sum_equiv (Equiv.subLeft (Q.1-q.1)) _ _ fun i => ?_
    rw [Equiv.subLeft_apply,show Q.1 - i - q.1 = Q.1 - q.1 - i by abel]
  refine (tail_assign (u := fun _ => a*t^2) ht hf hv hu hp Q q).trans ?_
  rw [←mul_sum,he]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hm (pow_nonneg ht 3))

end Weave
end Moat
