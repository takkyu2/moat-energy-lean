module

public import Moat.ShellAverage

/-! # Disjoint three-leg supports and the joint convex energy estimate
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

variable {U : Fin N → Kernel B}

omit [NeZero B] in
theorem exclusive (hP : 1 ≤ P) (hH : 0 < H) (hw : 0 < w)
    (hu : ∀ i, located Q (lower P H w i) (upper P H w i) (U i))
    (p q : Site B) :
    (∑ i, U i p q)^2 = ∑ i, U i p q ^ 2 := by
  rw [sq,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : U i p q = 0
  · simp [hi]
  have hz (j : Fin N) (_ : j ∈ univ) (hj : j ≠ i) : U j p q = 0 :=
    by_contra fun he => hj (disjoint hP hH hw (hu j) (hu i) he hi)
  rw [sum_eq_single_of_mem i (mem_univ _) hz,sq]

omit [NeZero B] in
theorem located_lift {l u : ℝ} (h : located Q l u T) : located Q l u (lift Q T) :=
  fun p q hn => h p q (right_ne_zero_of_mul hn)

theorem orthogonal (hP : 1 ≤ P) (hH : 0 < H) (hw : 0 < w)
    (hu : ∀ i, located Q (lower P H w i) (upper P H w i) (U i)) :
    second (mix U) = (∑ i, second (U i))/(N:ℝ)^2 := by
  simp only [second,mix,div_pow,exclusive hP hH hw hu,←sum_div,←mul_div_assoc,←mul_sum]
  rw [sum_comm (f:=fun i q => ∑ p, U i p q ^ 2)]
  exact congrArg (· / (N:ℝ)^2) (congrArg ((volume B)^2 * ·)
    (sum_congr rfl fun q _ => sum_comm))

def joint (Q : Site B) (N : ℕ) (f : Site B → ℝ) (T : Kernel B) :=
  (N:ℝ) * first (push f) + Weave.charge Q T

theorem convex (hP : 1 ≤ P) (hH : 0 < H) (hw : 0 < w)
    (hu : ∀ i, located Q (lower P H w i) (upper P H w i) (U i))
    (F : Fin N → Site B → ℝ) :
    expense Q (mean F) (mix U) ≤ (∑ i, joint Q N (F i) (U i))/(N:ℝ)^2 := by
  rw [expense,level,push_mean,lift_mix,orthogonal hP hH hw (fun i => located_lift (hu i))]
  refine (add_le_add (average_bound _) le_rfl).trans_eq ?_
  simp only [joint,Weave.charge,sum_add_distrib,←mul_sum,←sum_div]
  ring

theorem absolute (U : Fin N → Kernel B) :
    first (Moss.absolute (mix U)) ≤ ((N:ℝ) * ∑ i, first (Moss.absolute (U i))) / (N:ℝ)^2 := by
  refine le_trans ?_ (average_bound (fun i => Moss.absolute (U i)))
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun q _ =>
    pow_le_pow_left₀ (sum_nonneg fun p _ => abs_nonneg _) ?_ 2) (volume_pos B).le
  simp only [mean,Moss.absolute,mix,abs_div,Nat.abs_cast,←sum_div]
  rw [sum_comm (f:=fun i p => |U i p q|)]
  exact div_le_div_of_nonneg_right (sum_le_sum fun p _ => abs_sum_le_sum_abs ..) (by positivity)

end LogShell
end Moat
