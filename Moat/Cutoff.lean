module

public import Moat.Square

/-! # A logarithmic two-dimensional cutoff with explicit Dirichlet cost
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace HC
variable {L M K : ℕ} [NeZero L]

def ladder (q : ℕ) : Site L → ℂ := ∑ i ∈ range q, tent (2^i)

omit [NeZero L] in
theorem ladder_succ (q : ℕ) :
    ladder (L := L) (q+1) = ladder q + tent (2^q) := sum_range_succ _ _

omit [NeZero L] in
theorem ladder_diff (d : Site L) (q : ℕ) :
    delta d (ladder (q+1)) = delta d (ladder q) + delta d (tent (2^q)) := by
  funext x
  simp only [delta,ladder_succ,Pi.add_apply]
  abel

omit [NeZero L] in
theorem ladder_zero {q : ℕ} (hL : 2^q ≤ L) :
    ladder q (0 : Site L) = q := by
  rw [ladder,Finset.sum_apply]
  have he (i : ℕ) (hi : i ∈ range q) : tent (2^i) (0 : Site L) = 1 :=
    tent_zero ((Nat.pow_le_pow_right (by decide : 0 < 2) (mem_range.mp hi).le).trans hL)
      (by positivity)
  rw [sum_congr rfl he,sum_const,card_range,nsmul_eq_mul,mul_one]

omit [NeZero L] in
theorem ladder_even (q : ℕ) (x : Site L) : ladder q (-x) = ladder q x := by
  rw [ladder,Finset.sum_apply,Finset.sum_apply]
  simp_rw [tent_even]

theorem ladder_size {q : ℕ} (h : 2^q ≤ L) :
    size (ladder (L := L) q) ≤ (q : ℝ) * (2^q)^2 := by
  induction q with
  | zero => simp [ladder,size]
  | succ q ih =>
    have h' : 2^q ≤ L := le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)) h
    rw [ladder_succ]
    refine (size_add _ _).trans ((add_le_add (ih h') (tent_size h' (by positivity))).trans ?_)
    push_cast
    rw [pow_succ (2:ℝ) q]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (sq_nonneg ((2:ℝ)^q)),
      sq_nonneg ((2:ℝ)^q)]

theorem weight_add {X : Type} [Fintype X] (u v : X → ℂ) {c : ℝ}
    (h : ∀ x, ‖v x‖ ≤ c) :
    weight (u+v) ≤ weight u + (2 * size u + size v) * c := by
  simp only [weight,size,mul_sum,sum_mul,←sum_add_distrib,Pi.add_apply]
  refine sum_le_sum fun x _ => ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  linarith [mul_le_mul_of_nonneg_left (h x) (show 0 ≤ 2*‖u x‖ + ‖v x‖ by positivity)]

theorem ladder_grad {q : ℕ} (h : 2^q ≤ L) {d : Site L} (hd : Step d) :
    size (delta d (ladder q)) ≤ 2*2^q ∧ weight (delta d (ladder q)) ≤ 12*q := by
  induction q with
  | zero => simp [ladder,size,delta,weight]
  | succ q ih =>
    have h' : 2^q ≤ L := le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)) h
    obtain ⟨ha,hb⟩ := ih h'
    obtain ⟨hc,he⟩ := tent_step h' (by positivity) hd
    push_cast at hc he
    rw [ladder_diff]
    constructor
    · exact (size_add _ _).trans ((add_le_add ha he).trans_eq (by ring))
    · refine (weight_add _ _ hc).trans ((add_le_add hb (mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2)) he)
        (by positivity))).trans_eq ?_)
      push_cast
      field_simp
      ring

theorem cutoff {q : ℕ} (hq : 0 < q) (hL : 2^q ≤ L) :
    ∃ f : Site L → ℂ, f 0 = 1 ∧ (∀ x, f (-x) = f x) ∧
      size f ≤ (2^q : ℝ)^2 ∧ ∀ d, Step d → rms (delta d f) ≤ 4/√q := by
  let z := (q : ℂ)⁻¹
  have hz : ‖z‖ = (q : ℝ)⁻¹ := by rw [show z = _ from rfl,norm_inv,Complex.norm_natCast]
  have hp : 0 < (q : ℝ) := by exact_mod_cast hq
  refine ⟨z • ladder q,?_,?_,?_,?_⟩
  · rw [Pi.smul_apply,smul_eq_mul,ladder_zero hL]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hq.ne')
  · intro x
    rw [Pi.smul_apply,Pi.smul_apply,ladder_even]
  · rw [size_smul,hz]
    refine (mul_le_mul_of_nonneg_left (ladder_size hL) (by positivity :
      0 ≤ (q : ℝ)⁻¹)).trans_eq ?_
    field_simp
  · intro d hd
    have he : delta d (z • ladder q) = z • delta d (ladder q) := by
      funext x; simp [delta,mul_sub]
    rw [he,rms_smul,hz]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,rms_sq,div_pow,sq_sqrt hp.le]
    refine (mul_le_mul_of_nonneg_left (ladder_grad hL hd).2 (sq_nonneg _)).trans ?_
    field_simp
    norm_num

end HC
end Moat
