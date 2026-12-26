module

public import Moat.ShellSupport

/-! # The fourth moment uses only the active part of the dispersion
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

open Scatter Atlas
variable {r K δ C ε U h D L M I W : ℝ}

local notation "Ω" => Duet.tip B
local notation "πₛ" => prob (B:=B) C U h D
local notation "Tₛ" => Weave.kernel Ω t b f πₛ

theorem first_pos (f : Site B → ℝ) : 0 ≤ first f :=
  mul_nonneg (volume_pos B).le (sum_nonneg fun _ _ => sq_nonneg _)

theorem second_pos (T : Kernel B) : 0 ≤ second T :=
  mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

theorem joint_pos (Q : Site B) (N : ℕ) (f : Site B → ℝ) (T : Kernel B) :
    0 ≤ joint Q N f T :=
  add_nonneg (mul_nonneg (by positivity) (first_pos _)) (div_nonneg (second_pos _) (by norm_num))

theorem first_push (hf : ∀ p, f p ≠ 0 → Weave.dispersion p ≤ a) :
    first (push (push f)) ≤ a*first (push f) := by
  rw [first,first,mul_left_comm]
  conv_rhs => rhs; rw [mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => ?_) (volume_pos B).le
  by_cases hp : f p = 0
  · simp [push,hp]
  rw [push,mul_pow]
  exact mul_le_mul_of_nonneg_right (hf p hp) (sq_nonneg _)

theorem second_lift (hu : ∀ p q, T p q ≠ 0 → Weave.dispersion (last Q p q) ≤ a) :
    second (lift Q (lift Q T)) ≤ a*second (lift Q T) := by
  rw [second,second,mul_left_comm]
  conv_rhs => rhs; simp only [mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => sum_le_sum fun p _ => ?_) (sq_nonneg _)
  by_cases hp : T p q = 0
  · simp [lift,hp]
  rw [lift,mul_pow]
  exact mul_le_mul_of_nonneg_right (hu p q hp) (sq_nonneg _)

theorem bend (s : Scatter.Range B r K δ C ε U h D)
    (hf : ∀ p, f p ≠ 0 → Low δ U p) (hb : ∀ p, b p ≠ 0 → Low δ h p) :
    joint Ω N (push f) (lift Ω Tₛ) ≤ cap C * D^2 * joint Ω N f Tₛ := by
  have hu : U ≤ D := by
    have he := s.low.trans (mul_le_of_le_one_left s.hpos.le (by linarith [s.tol']))
    linarith only [he,s.span,s.hpos]
  have ha (p) (hp : f p ≠ 0) : Weave.dispersion p ≤ cap C * D^2 := by
    have hx := pow_le_pow_left₀ (abs_nonneg _) ((hf p hp).2.trans hu) 2
    rw [sq_abs] at hx
    exact hx.trans (le_mul_of_one_le_left (sq_nonneg _) (by unfold cap;nlinarith))
  have hc := (belongs (t:=t) s hf hb).2
  rw [joint,joint,Weave.charge,Weave.charge,mul_add,mul_left_comm _ (N:ℝ),←mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (first_push ha) (by positivity))
    (div_le_div_of_nonneg_right (second_lift hc) (by norm_num))

end LogShell
end Moat
