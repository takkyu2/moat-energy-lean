module

public import Moat.ShellPartition

/-! # Ordering and room at the lower and upper cutoffs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace LogShell

variable {N : ℕ} {P H w d : ℝ}

theorem in_shell_unique (hP : 1 ≤ P) (hH : 0 < H) (hw : 0 < w) {i j : Fin N} {a : ℝ}
    (hi : lower P H w i ≤ a ∧ a ≤ upper P H w i)
    (hj : lower P H w j ≤ a ∧ a ≤ upper P H w j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((before hP hH hw h).not_ge (hj.1.trans hi.2))
  · exact h
  exact False.elim ((before hP hH hw h).not_ge (hi.1.trans hj.2))

theorem inner_bound (hP : 2^40 ≤ P) (hH : 0 < H) (hw : 0 < w) (i : Fin N) :
    H*w*depth i ^ 40 ≤ lower P H w i := by
  have he := (mul_le_mul_of_nonneg_left (edge hP i).1 (mul_pos hH hw).le)
  have hp : 0 < P := by linarith
  exact he.trans (le_div_iff₀ (ratio_pos (depth_one i)) |>.mpr
    (mul_le_of_le_one_right (by positivity) (ratio_lt (depth_one i)).le))

theorem outer_bound (hP : 2^40 ≤ P) (hH : 0 < H) (hw : 0 < w) (hd : H*w*P^N ≤ d)
    (i : Fin N) : upper P H w i * depth i ^ 40 ≤ d := by
  have hp : 0 < P := by linarith
  have he : i.val + 1 + i.rev.val = N := by rw [Fin.val_rev];omega
  have hx : 0 ≤ upper P H w i := by unfold upper start; positivity
  refine (mul_le_mul_of_nonneg_left (edge hP i).2 hx).trans ?_
  rw [upper,start,mul_left_comm,←pow_succ',mul_assoc,←pow_add,he]
  exact hd

theorem span (hP : 2^40 ≤ P) (hH : 0 < H) (hw : 0 < w) (i : Fin N) :
    4*lower P H w i ≤ upper P H w i := by
  have hp : 0 < P := by linarith
  have h₀ := depth_one i
  have hh : 0 < start P H w i := by unfold start;positivity
  rw [lower,upper,←mul_div_assoc,div_le_iff₀ (ratio_pos h₀),mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ hh.le
  nlinarith only [hP,ratio_ge h₀]

theorem logarithm (hP : 2^40 ≤ P) (hH : 0 < H) (hw : 0 < w) (hL : 12 ≤ 2*log P)
    (i : Fin N) :
    ratio (depth i)*(2*log P) ≤ 2*log ((ratio (depth i))^2*upper P H w i/lower P H w i) := by
  have hr := ratio_pos (depth_one i)
  have hp : 0 < P := by linarith
  apply Scatter.Range.log_width (ratio_ge (depth_one i)) (ratio_lt (depth_one i)) hp hL
  · unfold lower start;positivity
  · rw [upper,lower,mul_div_cancel₀ _ hr.ne']

end LogShell
end Moat
