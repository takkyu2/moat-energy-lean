module

public import Moat.OrchardBlock

/-! # Bounds on annuli of the scaled angular and radial variables
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Orchard

variable {I : Type} {S : Finset I} {x y g : I → ℝ} {C p q a b : ℝ}


variable (ha : 0 < a) (hb : 0 < b)
    (hx : ∀ i ∈ S, a ≤ x i) (hy : ∀ i ∈ S, b ≤ y i)
    (hX : ∀ i ∈ S, x i ≤ 1) (hc : 0 ≤ C) (hh : Count S x y C)

theorem absorb (hp : 0 < p) (hp' : p ≤ 1) (hc : 0 ≤ C) :
    (5+log (1/p^2)+log (max 1 p/p))*(C*p^2*p)/(p/2)^2 +
      80*C*(p/2)*(2+log (1/(p/2))) ≤ 80*C*p*(2+log (1/p)) := by
  have h₁ := log_nonneg ((one_le_div hp).mpr hp')
  have h₂ : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [max_eq_left hp',show 1/p^2 = (1/p)^2 by ring,log_pow,
    show 1/(p/2) = 2*(1/p) by ring,log_mul (by norm_num) (by positivity)]
  push_cast
  field_simp
  linarith only [mul_nonneg hc h₁,mul_le_mul_of_nonneg_left h₂ hc,hc]

include ha hb hx hy hX hc hh

theorem annulus {R : Finset I} (hr : R ⊆ block S x y p q)
    (hp : 0 < p) (hp' : p ≤ 1) (hq : 0 < q) {d : ℝ} (hd : 0 < d)
    (hd' : ∀ i ∈ R, d ≤ x i+(y i)^2) :
    ∑ i ∈ R, potential (x i) (y i) ≤
      (5+log (1/p)+log (max 1 q/q))*(C*p*q)/d := by
  have he (i : I) (hi : i ∈ block S x y p q) : 0 ≤ factor (x i) (y i) :=
    nonnegative (ha.trans_le (hx i (mem.mp hi).1)) (hX i (mem.mp hi).1)
      (hb.trans_le (hy i (mem.mp hi).1))
  refine le_trans (b:=∑ i ∈ R, factor (x i) (y i)/d) (sum_le_sum fun i hi =>
    div_le_div_of_nonneg_left (he i (hr hi)) hd (hd' i hi)) ?_
  rw [←sum_div]
  exact div_le_div_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg hr
    (fun i hi _ => he i hi)).trans (factor_sum ha hb hx hy hc hh hp hp' hq)) hd.le

theorem small (hp : 0 < p) (hp' : p ≤ 1) :
    ∑ i ∈ block S x y (p^2) p, potential (x i) (y i) ≤
      80*C*p*(2+log (1/p)) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (p/b) (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ hb] at hn
  induction n generalizing p with
  | zero =>
    rw [pow_zero,one_mul] at hn
    have he : block S x y (p^2) p = ∅ := eq_empty_of_forall_notMem fun i hi =>
      not_lt_of_ge ((hy i (mem.mp hi).1).trans (mem.mp hi).2.2) hn
    rw [he,sum_empty]
    have := log_nonneg ((one_le_div hp).mpr hp')
    positivity
  | succ n ih =>
    rw [pow_succ',mul_assoc] at hn
    have hp₀ : p/2 ≤ p := by linarith
    have he : block S x y ((p/2)^2) (p/2) ⊆ block S x y (p^2) p := by
      intro i hi
      obtain ⟨h₁,h₂,h₃⟩ := mem.mp hi
      exact mem.mpr ⟨h₁,h₂.trans (pow_le_pow_left₀ (by positivity) hp₀ 2),h₃.trans hp₀⟩
    rw [←sum_sdiff he]
    refine (add_le_add (annulus ha hb hx hy hX hc hh sdiff_subset (by positivity)
      (by nlinarith only [hp,hp']) hp (by positivity : 0 < (p/2)^2) ?_)
      (ih (p:=p/2) (by positivity) (hp₀.trans hp') (by linarith only [hn]))).trans (absorb hp hp' hc)
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
    have h₃ := (mem.mp h₁).1
    by_cases h : x i ≤ (p/2)^2
    · have hl : p/2 ≤ y i := le_of_not_gt fun hh => h₂ (mem.mpr ⟨h₃,h,hh.le⟩)
      exact (pow_le_pow_left₀ (by positivity) hl 2).trans
        (le_add_of_nonneg_left (ha.le.trans (hx i h₃)))
    exact (not_le.mp h).le.trans (le_add_of_nonneg_right (sq_nonneg _))

end Orchard
end Moat
