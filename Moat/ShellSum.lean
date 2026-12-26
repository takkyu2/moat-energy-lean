module

public import Moat.ShellSingle

/-! # Summing main and error terms without a logarithmic loss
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

variable {g : Fin N → ℝ}

theorem inverse_sum (ha : 0 ≤ a) (h : ∀ i, g i ≤ a/depth i^2) :
    ∑ i, g i ≤ 5*a := by
  have ht (i : Fin N) : g i ≤ a*(1/depth i) := by
    rw [←mul_div_assoc,mul_one]
    exact (h i).trans (div_le_div_of_nonneg_left ha (depth_pos i)
      (le_self_pow₀ (depth_one i) (by decide)))
  refine (sum_le_sum fun i _ => ht i).trans ?_
  rw [←mul_sum,mul_comm (5:ℝ)]
  exact mul_le_mul_of_nonneg_left (summable N) ha

theorem weight_sum (ha : 0 ≤ a) (h : ∀ i, g i ≤ a/depth i^2) :
    5 * (∑ i, depth i*g i) ≤ 25*a := by
  have ht (i : Fin N) : depth i*g i ≤ a*(1/depth i) := by
    have hp := depth_pos i
    exact (mul_le_mul_of_nonneg_left (h i) hp.le).trans_eq (by field_simp)
  have he := sum_le_sum (s:=univ) (fun i _ => ht i)
  rw [←mul_sum] at he
  linarith only [he,mul_le_mul_of_nonneg_left (summable N) ha]

theorem principal_sum (hN : 0 < N) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (h : ∀ i, g i ≤ (N*a)*(E + d/depth i)) :
    (∑ i, g i)/(N:ℝ)^2 ≤ a*(E + 5*d/N) := by
  have hp : 0 < (N:ℝ) := by positivity
  refine (div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)).trans ?_
  rw [←mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have he : (∑ i : Fin N, d/depth i) ≤ d*5 := by
    simp only [show ∀ i : Fin N, d/depth i = d*(1/depth i) by intro;ring,←mul_sum]
    exact mul_le_mul_of_nonneg_left (summable N) hd
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl he) (by positivity : 0 ≤ (N:ℝ)*a)) (sq_nonneg _)) ?_
  field_simp
  exact le_of_eq (by ring)

theorem constant_sum (hN : 0 < N) (h : ∀ i, g i ≤ a) :
    ((N:ℝ) * ∑ i, g i)/(N:ℝ)^2 ≤ a := by
  have hp : 0 < (N:ℝ) := by positivity
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h i)
    hp.le) (sq_nonneg _)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem error_sum (hN : 0 < N) (ha : 0 ≤ a)
    (h : ∀ i, g i ≤ (a*N)/depth i^2) :
    (∑ i, g i)/(N:ℝ)^2 ≤ 5*a/N := by
  have hp : 0 < (N:ℝ) := by positivity
  refine (div_le_div_of_nonneg_right (inverse_sum (by positivity) h) (sq_nonneg _)).trans_eq ?_
  field_simp

end LogShell
end Moat
