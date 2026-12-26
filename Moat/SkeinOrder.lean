module

public import Moat.SkeinTransport

/-! # A recursive finite-difference norm and products of position weights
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

variable {A : Symbol L I}

def Ax (k : Site L) := k = ex L ∨ k = ey L
def Out (h : Site L × Site L) := Ax h.1 ∧ h.2 = 0 ∨ h.1 = 0 ∧ Ax h.2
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

def gain (d : ℝ) (P : List (Site L × Site L)) (j : Index L) :=
  (P.map fun h => ‖key (1/d) (boost h j)‖^2).prod

def loss (d : ℝ) (N : List (Site L × Site L)) (x : Site L) :=
  (N.map fun v => (‖factor d v.1 (v.2-x)‖^2)⁻¹).prod

theorem gain_pos (d : ℝ) (P : List (Site L × Site L)) (j : Index L) : 0 ≤ gain d P j := by
  induction P with
  | nil => simp [gain]
  | cons h P ih =>
    rw [show gain d (h::P) j = ‖key (1/d) (boost h j)‖^2*gain d P j by simp [gain]]
    exact mul_nonneg (sq_nonneg _) ih

theorem loss_pos (d : ℝ) (N : List (Site L × Site L)) (x : Site L) : 0 ≤ loss d N x := by
  induction N with
  | nil => simp [loss]
  | cons v N ih =>
    rw [show loss d (v::N) x = (‖factor d v.1 (v.2-x)‖^2)⁻¹*loss d N x by simp [loss]]
    exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) ih

def price (d : ℝ) (N : List (Site L × Site L)) (T : Input L I E) :=
  ∑ u, loss d N u * ∑ i, ‖T u i‖^2

def debit (d : ℝ) (P N : List (Site L × Site L)) (A : Symbol L I) (T : Input L I E) :=
  ∑ j, gain d P j * loss d N j.1 * ‖field A T j‖^2

theorem shift_price (d : ℝ) (v : Site L × Site L) (N : List (Site L × Site L))
    (T : Input L I E) : price d N (strip d v T) = price d (v::N) T := by
  simp only [price,loss,List.map_cons,List.prod_cons,strip,norm_smul,norm_inv,
    mul_pow,inv_pow,←mul_sum]
  exact sum_congr rfl fun u _ => by ring

end Skein
end Moat
