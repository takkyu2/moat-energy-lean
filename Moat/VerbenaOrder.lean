module

public import Moat.VerbenaTransport

/-! # Mixed regularity in the total and three free momenta
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Verbena

open Moat.Twill
variable {L : ℕ} [NeZero L] {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y z k p q : Site L} {a b d t B : ℝ} {n : ℕ}

open Moat.Skein (Ax strip loss loss_pos price shift_price negative negative_eq negative_pair in_valid)
variable {A : Symbol L I}


def Out (s : Skein.Index L) := Skein.Step s
def Step (v : Index L) := Ax v.1 ∧ v.2 = 0 ∨ v.1 = 0 ∧ Out v.2

def Regular (d B : ℝ) : ℕ → Symbol L I → Prop
  | 0,A => Quota A B
  | m+1,A => Regular d B m A ∧ ∀ h, Step h → Regular d B m (delta d h A)

theorem Regular.down (h : Regular d B (n+1) A) : Regular d B n A := by
  rw [Regular] at h
  exact h.1

theorem Regular.diff (h : Regular d B (n+1) A) {v : Index L} (hv : Step v) :
    Regular d B n (delta d v A) := by
  rw [Regular] at h
  exact h.2 v hv

def gain (d : ℝ) (P : List (Skein.Index L)) (j : Index L) :=
  (P.map fun h => ‖key (1/d) (boost h j)‖^2).prod

theorem gain_pos (d : ℝ) (P : List (Skein.Index L)) (j : Index L) : 0 ≤ gain d P j := by
  induction P with
  | nil => simp [gain]
  | cons h P ih =>
    rw [show gain d (h::P) j = ‖key (1/d) (boost h j)‖^2*gain d P j by simp [gain]]
    exact mul_nonneg (sq_nonneg _) ih

def debit (d : ℝ) (P : List (Skein.Index L)) (N : List (Site L × Site L)) (A : Symbol L I) (T : Input L I E) :=
  ∑ j, gain d P j * loss d N j.1 * ‖field A T j‖^2

end Verbena
end Moat
