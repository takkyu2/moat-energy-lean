module

public import Moat.ShellMark

/-! # Convexity, weighted summation and the exact pair constraint
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace LogShell

open Moat.Weave Moat.Duet
variable {B N : ℕ} [NeZero B] {Q p q k : Site B} {A T : Kernel B}
    {f b : Site B → ℝ} {P H w x y t a d E : ℝ}

def mean (F : Fin N → Site B → ℝ) (p : Site B) := (∑ i, F i p) / N
def mix (U : Fin N → Kernel B) (p q : Site B) := (∑ i, U i p q) / N

variable {F : Fin N → Site B → ℝ} {U : Fin N → Kernel B}

theorem measure (hN : 0 < N) (h : ∀ i, ∑ p, F i p = t^2) :
    ∑ p, mean F p = t^2 := by
  simp only [mean,←sum_div]
  rw [sum_comm]
  simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity : 0 < (N:ℝ)).ne'

omit [NeZero B] in
theorem reflect (h : ∀ i p, F i (-p) = F i p) (p : Site B) :
    mean F (-p) = mean F p := by simp only [mean,h]

omit [NeZero B] in
theorem full (h : ∀ i, Full Q (U i)) : Full Q (mix U) := by
  constructor
  · intro p q
    unfold mix
    exact congrArg (· / (N:ℝ)) (sum_congr rfl fun i _ => (h i).1 p q)
  intro p q
  unfold mix
  exact congrArg (· / (N:ℝ)) (sum_congr rfl fun i _ => (h i).2 p q)

omit [NeZero B] in
theorem push_mean (F : Fin N → Site B → ℝ) :
    push (mean F) = mean (fun i => push (F i)) := by
  funext p
  simp only [push,mean,←mul_sum,mul_div_assoc]

omit [NeZero B] in
theorem lift_mix (Q : Site B) (U : Fin N → Kernel B) :
    lift Q (mix U) = mix (fun i => lift Q (U i)) := by
  funext p q
  simp only [lift,mix,←mul_sum,mul_div_assoc]

theorem residual_mean (t : ℝ) (F : Fin N → Site B → ℝ) (U : Fin N → Kernel B) :
    Duet.residual t (mean F) (mix U) = mean (fun i => Duet.residual t (F i) (U i)) := by
  funext q
  simp only [Duet.residual,marginal,mix,mean,sum_sub_distrib,←mul_sum,←sum_div]
  rw [sum_comm]
  ring

theorem average_bound (F : Fin N → Site B → ℝ) :
    first (mean F) ≤ ((N:ℝ) * ∑ i, first (F i)) / (N:ℝ)^2 := by
  have he (p : Site B) : (∑ i, F i p)^2 ≤ N * ∑ i, F i p^2 := by
    simpa using variance (f:=fun _ : Fin N => (1:ℝ)) (fun _ => zero_le_one) (fun i => F i p)
  simp only [first,mean,div_pow,←sum_div,←mul_div_assoc,←mul_sum]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => he p) (volume_pos B).le).trans_eq ?_
  rw [←mul_sum,sum_comm,mul_left_comm]

theorem weighted_bound (F : Fin N → Site B → ℝ) :
    first (mean F) ≤ (5 * ∑ i, depth i * first (F i)) / (N:ℝ)^2 := by
  have he (p : Site B) : (∑ i, F i p)^2 ≤ 5 * ∑ i, depth i * F i p^2 := by
    have hd (i : Fin N) := depth_pos i
    have hh := variance (f:=fun i : Fin N => 1/depth i) (fun i => (by have := hd i; positivity))
      (fun i => depth i * F i p)
    have h₀ (i : Fin N) : 1/depth i * (depth i * F i p) = F i p := by
      have := hd i;field_simp
    have h₁ (i : Fin N) : 1/depth i * (depth i * F i p)^2 = depth i * F i p ^ 2 := by
      have := hd i;field_simp
    simp only [h₀,h₁] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (summable N)
      (sum_nonneg fun i _ => mul_nonneg (hd i).le (sq_nonneg _)))
  simp only [first,mean,div_pow,←sum_div,←mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => he p) (volume_pos B).le).trans_eq ?_
  rw [←mul_sum,sum_comm]
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun p _ => by ring

end LogShell
end Moat
