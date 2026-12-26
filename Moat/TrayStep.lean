module

public import Moat.SkeinBill

/-! # Local difference bounds including all shifts in a finite stencil
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tray

open Moat.Skein Moat.Chords
variable {L : ℕ} [NeZero L] {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
    {x y z u : Index L} {n : ℕ} {a b d t B C D σ : ℝ}
    {E F G : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G]
    {A : Index L → E} {R : Index L → F} {P : E → Prop} {Q : F → Prop}
local notation "𝑉" => volume L

def shift (d : ℝ) (u : Index L) (A : Index L → E) (x : Index L) :=
  (1/d) • (A x - A (x-u))

def Reach : ℕ → Index L → Index L → Prop
  | 0,x,y => y = x
  | n+1,x,y => Reach n x y ∨ ∃ u, Step u ∧ Reach n (x-u) y

theorem here (n : ℕ) (x : Index L) : Reach n x x := by
  induction n with
  | zero => rfl
  | succ n ih => exact Or.inl ih

def At (d : ℝ) (P : E → Prop) : ℕ → (Index L → E) → Index L → Prop
  | 0,A,x => P (A x)
  | n+1,A,x => At d P n A x ∧ ∀ u, Step u → At d P n A (x-u) ∧ At d P n (shift d u A) x

theorem At.drop (h : At d P (n+1) A x) : At d P n A x := h.1
theorem At.walk (h : At d P (n+1) A x) (hu : Step u) : At d P n A (x-u) := (h.2 u hu).1
theorem At.diff (h : At d P (n+1) A x) (hu : Step u) :
    At d P n (shift d u A) x := (h.2 u hu).2

theorem At.point (h : At d P n A x) : P (A x) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.drop

theorem At.value (h : At d P n A x) (hy : Reach n x y) : P (A y) := by
  induction n generalizing x with
  | zero => rw [show y = x from hy]; exact h.point
  | succ n ih =>
    rcases hy with hy|⟨u,hu,hy⟩
    · exact ih h.drop hy
    exact ih (h.walk hu) hy

theorem At.mono {S : E → Prop} (h : At d P n A x) (he : ∀ v, P v → S v) :
    At d S n A x := by
  induction n generalizing A x with
  | zero => exact he _ h
  | succ n ih => exact ⟨ih h.drop,fun _ hu => ⟨ih (h.walk hu),ih (h.diff hu)⟩⟩

theorem At.map (h : At d P n A x) (f : E → F)
    (hd : ∀ v w, f ((1/d) • (v-w)) = (1/d) • (f v-f w))
    (he : ∀ v, P v → Q (f v)) : At d Q n (fun y => f (A y)) x := by
  induction n generalizing A x with
  | zero => exact he _ h
  | succ n ih =>
    refine ⟨ih h.drop,fun u hu => ⟨ih (h.walk hu),?_⟩⟩
    rw [show shift d u (fun y => f (A y)) = (fun y => f (shift d u A y)) by
      funext y;exact (hd ..).symm]
    exact ih (h.diff hu)

theorem At.const {v : E} (hv : P v) (hp : P 0) (d : ℝ) (n : ℕ) (x : Index L) :
    At d P n (fun _ => v) x := by
  induction n generalizing v x with
  | zero => exact hv
  | succ n ih =>
    refine ⟨ih hv _,fun u hu => ⟨ih hv _,?_⟩⟩
    rw [show shift d u (fun _ => v) = (fun _ => 0) by funext; simp [shift]]
    exact ih hp _

end Tray
end Moat
