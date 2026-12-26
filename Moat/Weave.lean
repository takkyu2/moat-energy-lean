module

public import Moat.DuetTrial

/-! # Permuting one assigned and two scattered momenta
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

def last (Q p q : Site B) := Q-p-q

def sweep (Q : Site B) (A : Kernel B) (p q : Site B) :=
  let r := last Q p q
  A p q + A q p + A p r + A r p + A q r + A r q

def row (A : Kernel B) (p : Site B) := ∑ q, A p q

def col (A : Kernel B) (q : Site B) := ∑ p, A p q

def tail (Q : Site B) (A : Kernel B) (q : Site B) := ∑ p, A p (last Q p q)

omit [NeZero B] in
theorem swap (Q p q : Site B) : last Q p q = last Q q p := by unfold last; abel

omit [NeZero B] in
theorem undo (Q p q : Site B) : last Q p (last Q p q) = q := by unfold last; abel

omit [NeZero B] in
theorem undo' (Q p q : Site B) : last Q (last Q p q) q = p := by rw [swap,swap Q p q,undo]

omit [NeZero B] in
theorem symmetric (Q : Site B) (A : Kernel B) : Full Q (sweep Q A) := by
  constructor <;> intro p q <;> simp only [sweep]
  · rw [swap];abel
  · rw [show Q-p-q = last Q p q from rfl,undo'];abel

omit [NeZero B] in
theorem sub (Q : Site B) (A C : Kernel B) :
    sweep Q (A-C) = sweep Q A - sweep Q C := by
  funext p q
  simp only [sweep,Pi.sub_apply]
  abel

theorem last_sum {M : Type} [AddCommMonoid M] (Q p : Site B) (f : Site B → M) :
    ∑ q, f (last Q p q) = ∑ q, f q :=
  Equiv.sum_comp (Equiv.subLeft (Q-p)) f

theorem last_sum' {M : Type} [AddCommMonoid M] (Q q : Site B) (f : Site B → M) :
    ∑ p, f (last Q p q) = ∑ p, f p := by
  simp_rw [swap Q _ q]
  exact last_sum Q q f

theorem marginal_sweep (Q : Site B) (A : Kernel B) (q : Site B) :
    marginal (sweep Q A) q = 2*(row A q + col A q + tail Q A q) := by
  have ht : ∑ p, A (last Q p q) p = tail Q A q := by
    rw [tail,←last_sum' Q q (fun p => A p (last Q p q))]
    simp_rw [undo']
  simp only [marginal,sweep,sum_add_distrib,ht,last_sum' Q q (A q),
    last_sum' Q q (fun p => A p q),row,col,tail]
  ring

theorem sum_tail (Q : Site B) (A : Kernel B) : ∑ q, tail Q A q = ∑ p, row A p := by
  rw [show (fun q => tail Q A q) = fun q => ∑ p, A p (last Q p q) from rfl,sum_comm]
  exact sum_congr rfl fun p _ => last_sum Q p (A p)

end Weave
end Moat
