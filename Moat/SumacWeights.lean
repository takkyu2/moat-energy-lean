module

public import Moat.SumacTower

/-! # Localization prices for zero to three remaining annihilations
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Sumac
open Moat.Cradle
variable {X I : Type} [Fintype X] [Fintype I] {H : I → X → ℂ}
    {w : I → ℝ} {r e : ℝ} {f : I → Wave X} {V : I → I → Wave X}
    {T : I → I → I → Wave X}

def amount (T : I → I → I → Wave X) := ∑ i, mass (T i)

def surface (w : I → ℝ) (T : I → I → I → Wave X) :=
  ∑ i, w i * front w (T i)

def first (H : I → X → ℂ) (w : I → ℝ) (T : I → I → I → Wave X) :=
  ∑ i, ∑ j, w i/w j * front w (slice H T i j)

def second (H : I → X → ℂ) (w : I → ℝ) (T : I → I → I → Wave X) :=
  ∑ i, ∑ j, w i/w j * mid H w (slice H T i j)

def third (H : I → X → ℂ) (w : I → ℝ) (T : I → I → I → Wave X) :=
  ∑ i, ∑ j, w i/w j * back H w (slice H T i j)

theorem first_eq (H : I → X → ℂ) (w : I → ℝ) (T : I → I → I → Wave X) :
    first H w T = ∑ i, w i * mid H w (T i) := by
  simp only [first,front,mid,row,slice,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem second_eq (H : I → X → ℂ) (w : I → ℝ) (T : I → I → I → Wave X) :
    second H w T = ∑ i, w i * back H w (T i) := by
  simp only [second,mid,back,net,drift,row,slice,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem signs (hw : ∀ i, 1 ≤ w i) (H : I → X → ℂ) (V : I → I → Wave X) :
    0 ≤ front w V ∧ 0 ≤ mid H w V ∧ 0 ≤ back H w V := by
  have hp (i : I) := zero_lt_one.trans_le (hw i)
  exact ⟨sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg
      (mul_pos (hp i) (hp j)).le (sq_nonneg _),
    sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg
      (div_pos (hp i) (hp j)).le (sum_nonneg fun l _ => mul_nonneg (hp l).le (sq_nonneg _)),
    sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg
      (div_pos (hp i) (hp j)).le (net_nonneg hp _)⟩

theorem dominate (hw : ∀ i, 1 ≤ w i) (H : I → X → ℂ) (T : I → I → I → Wave X) :
    (∑ i, front w (T i)) ≤ surface w T ∧
    (∑ i, mid H w (T i)) ≤ first H w T ∧
    (∑ i, back H w (T i)) ≤ second H w T := by
  rw [first_eq,second_eq]
  exact ⟨sum_le_sum fun i _ => le_mul_of_one_le_left (signs hw H _).1 (hw i),
    sum_le_sum fun i _ => le_mul_of_one_le_left (signs hw H _).2.1 (hw i),
    sum_le_sum fun i _ => le_mul_of_one_le_left (signs hw H _).2.2 (hw i)⟩

end Sumac
end Moat
