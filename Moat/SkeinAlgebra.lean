module

public import Moat.SkeinOrder

/-! # Algebra of the finite-difference bounds
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Skein

open Moat.Twill
variable {L : ℕ} [NeZero L] {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y z k p q : Site L} {a b d t B : ℝ} {n : ℕ}

variable {A C : Symbol L I} {D : ℝ}

theorem Regular.toQuota (h : Regular d B n A) : Quota A B := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.down
theorem Regular.nonneg (h : Regular d B n A) : 0 ≤ B :=
  (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _).trans (h.toQuota 0)
theorem Regular.mono (h : Regular d B n A) (h' : B ≤ D) : Regular d D n A := by
  induction n generalizing A with
  | zero =>
    rw [Regular]
    exact fun k => (h.toQuota k).trans h'
  | succ n ih =>
    rw [Regular]
    exact ⟨ih h.down,fun v hv => ih (h.diff hv)⟩
theorem Regular.add (h : Regular d B n A) (g : Regular d D n C) :
    Regular d (2*B+2*D) n (fun w i => A w i+C w i) := by
  induction n generalizing A C with
  | zero =>
    rw [Regular]
    intro k
    refine le_trans ?_ (add_le_add
      (mul_le_mul_of_nonneg_left (h.toQuota k) (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left (g.toQuota k) (by norm_num : (0:ℝ) ≤ 2)))
    simp only [mul_sum,←sum_add_distrib]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => add_le ..
  | succ n ih =>
    rw [Regular]
    refine ⟨ih h.down g.down,fun v hv => ?_⟩
    rw [show delta d v (fun w i => A w i+C w i) =
      fun w i => delta d v A w i + delta d v C w i by funext w i;unfold delta;ring]
    exact ih (h.diff hv) (g.diff hv)
theorem Regular.scale (h : Regular d B n A) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    Regular d B n (fun w i => c*A w i) := by
  induction n generalizing A with
  | zero =>
    rw [Regular]
    intro k
    refine le_trans ?_ (h.toQuota k)
    refine sum_le_sum fun p _ => sum_le_sum fun q _ => sum_le_sum fun i _ => ?_
    rw [norm_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hc) _
  | succ n ih =>
    rw [Regular]
    refine ⟨ih h.down,fun v hv => ?_⟩
    rw [show delta d v (fun w i => c*A w i) =
      fun w i => c*delta d v A w i by funext w i;unfold delta;ring]
    exact ih (h.diff hv)
def move (h : Index L) (A : Symbol L I) : Symbol L I := fun w => A (w-h)
theorem Regular.move (h : Regular d B n A) (u : Index L) :
    Regular d B n (Skein.move u A) := by
  induction n generalizing A with
  | zero =>
    rw [Regular]
    intro k
    refine le_trans ?_ (h.toQuota (k-u.1))
    refine le_of_eq (Fintype.sum_equiv (Equiv.subRight u.2.1) _ _ fun p => ?_)
    refine Fintype.sum_equiv (Equiv.subRight u.2.2) _ _ fun q => ?_
    rfl
  | succ n ih =>
    rw [Regular]
    refine ⟨ih h.down,fun v hv => ?_⟩
    rw [show delta d v (Skein.move u A) =
      Skein.move u (delta d v A) by funext w i;unfold delta Skein.move;rw [sub_right_comm]]
    exact ih (h.diff hv)

end Skein
end Moat
