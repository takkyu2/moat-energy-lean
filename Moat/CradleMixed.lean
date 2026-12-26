module

public import Moat.CradleBasis

/-! # The exchange contractions against a single-creation test
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cradle

variable {X I : Type} [Fintype X] [Fintype I] {H : I → X → ℂ}
    {w : I → ℝ} {r e : ℝ}

def mass (V : I → I → Wave X) := ∑ i, size (V i)

def front (w : I → ℝ) (V : I → I → Wave X) :=
  ∑ i, ∑ j, w i*w j*‖V i j‖^2

def mix (R V : I → I → Wave X) :=
  ∑ i, ∑ j, (⟪R i j,V i j⟫_ℂ).re

def flip (V : I → I → Wave X) (i j : I) := V j i

theorem flip_front (w : I → ℝ) (V : I → I → Wave X) :
    front w (flip V) = front w V := by
  unfold front flip
  rw [sum_comm]
  simp only [mul_comm (w _) (w _)]

theorem mix_cost (hw : ∀ i, 1 ≤ w i) (he : 0 < e) (R V : I → I → Wave X) :
    2*mix R V ≤ (1/e)*net w R + e*front w V := by
  have hw' (i : I) : 0 < w i := zero_lt_one.trans_le (hw i)
  simp only [mix,net,front,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  refine (young (hw' i) (mul_pos he (hw' j)) (R i j) (V i j)).trans ?_
  refine add_le_add (le_of_eq (by ring)) ?_
  rw [←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  refine (div_le_self (mul_pos he (hw' j)).le (hw i)).trans ?_
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (hw' j).le (hw i)) he.le

theorem swap_unit (V : I → I → Wave X) : swap V ≤ mass V := by
  simpa only [net,one_div,inv_one,one_mul,mass,size] using
    swap_le (w:=fun _ => 1) (fun _ => zero_lt_one) V

theorem mix_flip (R V : I → I → Wave X) : mix V (flip R) = mix R (flip V) := by
  unfold mix flip
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [←inner_conj_symm,Complex.conj_re]

theorem mix_swap (R V : I → I → Wave X) (r : ℝ) :
    swap (fun i j => R i j + (r:ℂ) • V i j) =
      swap R + r^2*swap V + r*(2*mix R (flip V)) := by
  have hm := mix_flip R V
  simp only [swap,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,Complex.add_re,Complex.mul_re,Complex.ofReal_im,
    Complex.ofReal_re,zero_mul,sub_zero,sum_add_distrib,←mul_sum]
  unfold mix flip at hm ⊢
  rw [hm]
  ring

theorem second (hr : 0 ≤ r) (hw : ∀ i, 1 ≤ w i) (he : 0 < e)
    (R V : I → I → Wave X) :
    swap (fun i j => R i j + (r:ℂ) • V i j) ≤
      net w R + r^2*mass V + r*((1/e)*net w R + e*front w V) := by
  have hh := mix_cost hw he R (flip V)
  rw [flip_front] at hh
  rw [mix_swap]
  exact add_le_add (add_le_add (swap_le (fun i => zero_lt_one.trans_le (hw i)) R)
    (mul_le_mul_of_nonneg_left (swap_unit V) (sq_nonneg _))) (mul_le_mul_of_nonneg_left hh hr)

end Cradle
end Moat
