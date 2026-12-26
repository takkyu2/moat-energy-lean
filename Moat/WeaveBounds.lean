module

public import Moat.WeaveRepair

/-! # Three finite bounds feeding the displaced block trial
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

variable {b w : Site B → ℝ} {m H F R : ℝ}

def kernel (Q : Site B) (t : ℝ) (b f : Site B → ℝ) (P : Kernel B) :=
  repair Q b (assign t f P)

def sizeBound (t F M H : ℝ) := 72*(t^2 * F * H + M * (t^6 * H))

theorem kernel_sym (Q : Site B) (t : ℝ) (b f : Site B → ℝ) (P : Kernel B) :
    Full Q (kernel Q t b f P) := repair_sym _ _ _

theorem size_bound (Q : Site B) (ht : 0 ≤ t) (hf : ∀ p, 0 ≤ f p) (hs : ∑ p, f p = t^2)
    (hb : ∀ p, 0 ≤ b p) (hb' : ∑ p, b p = 1) (hm : ∀ p, b p ≤ m)
    (hF : Duet.first f ≤ F) (hH : 0 ≤ H)
    (hp : ∀ p, f p ≠ 0 → moment (fun _ => 1) (P p) ≤ H) :
    Duet.second (kernel Q t b f P) ≤ sizeBound t F (volume B*m) H := by
  have hm' := (hb 0).trans (hm 0)
  refine (corrected_size Q (assign t f P) (spread b (assign t f P))).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add
    ((assign_size hp t).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hF (sq_nonneg _)) hH))
    ((spread_size hb hb' hm _).trans (mul_le_mul_of_nonneg_left
      (col_moment (fun _ => zero_le_one) ht hf hs hp) (mul_nonneg (volume_pos _).le hm'))))
    (by norm_num)

theorem strain_bound (ht : 0 ≤ t) (hf : ∀ p, 0 ≤ f p) (hs : ∑ p, f p = t^2)
    (hb : ∀ p, 0 ≤ b p) (hb' : ∑ p, b p = 1) (hm : ∀ p, b p ≤ m)
    (hp : ∀ p k, 0 ≤ P p k) (hp' : ∀ p, f p ≠ 0 → ∑ k, P p k = 1)
    (he : ∀ p, tail Q (assign t f P) p ≤ m*t^3)
    (hR : Duet.second (kernel Q t b f P) ≤ R) :
    strain t f (kernel Q t b f P) ≤ 24*(volume B*m)*t^6 + 2*t^2*R :=
  add_le_add (residual_bound (assign_nonneg ht hf hp) hb hb' hm (assign_row hp' t) hs he)
    (mul_le_mul_of_nonneg_left hR (by positivity))

def unitCost (Q : Site B) (a t : ℝ) (P : Kernel B) (p : Site B) :=
  dispersion p + (1+a)*t^2*rate Q p P

theorem total_cost (Q : Site B) (a t : ℝ) (f : Site B → ℝ) (P : Kernel B) :
    Duet.first (push f) + (1+a)*budget Q (assign t f P) =
      volume B * ∑ p, unitCost Q a t P p * f p ^ 2 := by
  rw [assign_cost,Duet.first]
  simp only [push,unitCost,dispersion,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun p _ => by ring

theorem expense_bound (ht : 0 ≤ t) (hf : ∀ p, 0 ≤ f p) (hs : ∑ p, f p = t^2)
    (hb : ∀ p, 0 ≤ b p) (hb' : ∑ p, b p = 1) (hm : ∀ p, b p ≤ m)
    (hw : ∀ k, 0 ≤ w k)
    (hc : ∀ p k, b p ≠ 0 → col (assign t f P) k ≠ 0 → toll Q dispersion p k ≤ w k)
    (he : ∀ p, f p ≠ 0 → moment w (P p) ≤ H)
    (hd : Separated Q (assign t f P)) (ha : 0 < a) :
    expense Q f (kernel Q t b f P) ≤
      volume B * ∑ p, unitCost Q a t P p * f p^2 +
      (1+1/a)*(6*(volume B*m*(t^6*H))) := by
  have hm' := (hb 0).trans (hm 0)
  have he' := (spread_cost hb hb' hm hw hc).trans
    (mul_le_mul_of_nonneg_left (col_moment hw ht hf hs he) (mul_nonneg (volume_pos _).le hm'))
  rw [←total_cost,add_assoc]
  exact add_le_add le_rfl ((corrected_budget hd _ ha).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left he' (by norm_num)) (by positivity))))

end Weave
end Moat
