module

public import Moat.Weave

/-! # Redistributing a one-leg multiplier across all six permutations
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

def toll (Q : Site B) (w : Site B → ℝ) (p q : Site B) := w p + w q + w (last Q p q)

def price (Q : Site B) (w : Site B → ℝ) (A : Kernel B) :=
  ∑ p, ∑ q, toll Q w p q * A p q^2

def pay (Q : Site B) (w : Site B → ℝ) (A : Kernel B) :=
  ∑ q, ∑ p, w (last Q p q) * A p q^2

variable (Q : Site B) (w : Site B → ℝ) (A : Kernel B)

theorem trace_row : ∑ q, w q * row A q = ∑ p, ∑ q, w p * A p q := by
  simp only [row,mul_sum]

theorem trace_col : ∑ q, w q * col A q = ∑ p, ∑ q, w q * A p q := by
  simp only [col,mul_sum]
  rw [sum_comm]

theorem trace_tail : ∑ q, w q * tail Q A q = ∑ p, ∑ q, w (last Q p q) * A p q := by
  simp only [tail,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [←last_sum Q p (fun q => w q * A p (last Q p q))]
  simp_rw [undo]

theorem trace_sweep :
    ∑ q, ∑ p, w (last Q p q) * sweep Q A p q =
      2 * ∑ p, ∑ q, toll Q w p q * A p q := by
  have he : ∑ q, ∑ p, w (last Q p q) * sweep Q A p q =
      ∑ q, w q * marginal (sweep Q A) q := by
    simp only [marginal,mul_sum]
    rw [sum_comm,sum_comm (f := fun q p => w q * sweep Q A p q)]
    refine sum_congr rfl fun p _ => ?_
    rw [←last_sum Q p (fun q => w q * sweep Q A p q)]
    simp only [sweep,undo]
    refine sum_congr rfl fun q _ => ?_
    ring
  rw [he]
  simp_rw [marginal_sweep,mul_left_comm (w _) 2,←mul_sum]
  simp only [mul_add,sum_add_distrib,trace_row,trace_col,trace_tail,toll,add_mul]

end Weave
end Moat
