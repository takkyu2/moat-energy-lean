module

public import Moat.CradleMixed

/-! # Two weighted lowerings suffice for the entire normal-ordered remainder
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cradle

variable {X I : Type} [Fintype X] [Fintype I] {H : I → X → ℂ}
    {w : I → ℝ} {r e : ℝ}

def row (H : I → X → ℂ) (V : I → I → Wave X) (i j l : I) :=
  lower (H j) (V i l)

def middle (H : I → X → ℂ) (w : I → ℝ) (V : I → I → Wave X) :=
  ∑ i, ∑ j, w i/w j*size (row H V i j)

def back (H : I → X → ℂ) (w : I → ℝ) (V : I → I → Wave X) :=
  ∑ i, ∑ j, w i/w j*net w (drift H (row H V i j))

def mid (H : I → X → ℂ) (w : I → ℝ) (V : I → I → Wave X) :=
  ∑ i, ∑ j, w i/w j*∑ l, w l*‖row H V i j l‖^2

theorem middle_le (hw : ∀ i, 1 ≤ w i) (H : I → X → ℂ) (V : I → I → Wave X) :
    middle H w V ≤ mid H w V := by
  have hp (i : I) : 0 < w i := zero_lt_one.trans_le (hw i)
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (sum_le_sum fun l _ =>
      le_mul_of_one_le_left (sq_nonneg _) (hw l)) (div_pos (hp i) (hp j)).le

theorem row_le (hw : ∀ i, 1 ≤ w i) (H : I → X → ℂ) (V : I → I → Wave X) :
    (∑ i, net w (drift H (V i))) ≤ mid H w V := by
  have hp (i : I) : 0 < w i := zero_lt_one.trans_le (hw i)
  refine sum_le_sum fun i _ => ?_
  rw [net,sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun l _ => ?_
  change (w l/w j)*‖row H V i j l‖^2 ≤ _
  rw [←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (hp l).le (hw i)) (hp j).le

def rem (H : I → X → ℂ) (f : I → Wave X) (V : I → I → Wave X) (i j : I) :=
  drift H f i j + form H (row H V i j)

theorem tail (hH : Canon H r) (hr : 0 ≤ r) (hw : ∀ i, 1 ≤ w i)
    (f : I → Wave X) (V : I → I → Wave X) :
    net w (rem H f V) ≤ 2*net w (drift H f) + 2*(r*mid H w V + back H w V) := by
  have hp (i : I) : 0 < w i := zero_lt_one.trans_le (hw i)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (middle_le hw H V) hr) le_rfl)
    (by norm_num : (0:ℝ) ≤ 2)))
  unfold middle back
  rw [net,net]
  simp only [mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have hh := pow_le_pow_left₀ (norm_nonneg _)
    (norm_add_le (drift H f i j) (form H (row H V i j))) 2
  have hs := one hH hp (row H V i j)
  have he : ‖rem H f V i j‖^2 ≤
      2*‖drift H f i j‖^2 + 2*(r*size (row H V i j) + net w (drift H (row H V i j))) := by
    unfold rem
    linarith only [hh,hs,sq_nonneg (‖drift H f i j‖-‖form H (row H V i j)‖)]
  refine (mul_le_mul_of_nonneg_left he (div_pos (hp i) (hp j)).le).trans_eq ?_
  ring

end Cradle
end Moat
