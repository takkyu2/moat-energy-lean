module

public import Moat.ChiveMatrix

/-! # Iterated difference control by the operator norm on every fiber
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Chive
variable {X Y I J E : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype Y] [Fintype I] [Fintype J]
    {B D d : ℝ} {n : ℕ} {A C : X × Y → I → ℂ} {S : X × Y → Prop}
set_option maxHeartbeats 750000

def delta (d : ℝ) (h : X × Y) (A : X × Y → I → ℂ) :=
  fun w i => ((1/d:ℝ):ℂ)*(A w i-A (w-h) i)
def move (h : X × Y) (A : X × Y → I → ℂ) := fun w => A (w-h)

def Control (S : X × Y → Prop) (d B : ℝ) : ℕ → (X × Y → I → ℂ) → Prop
  | 0,A => ∀ k, Bound (fun u => A (k,u)) B
  | m+1,A => Control S d B m A ∧ ∀ h, S h → Control S d B m (delta d h A)

theorem Control.down (h : Control S d B (n+1) A) : Control S d B n A := by
  rw [Control] at h;exact h.1

theorem Control.diff (h : Control S d B (n+1) A) {v : X × Y} (hv : S v) :
    Control S d B n (delta d v A) := by
  rw [Control] at h;exact h.2 v hv

theorem Control.bound (h : Control S d B n A) (k : X) :
    Bound (fun u => A (k,u)) B := by
  induction n with
  | zero => rw [Control] at h; exact h k
  | succ n ih => exact ih h.down

theorem Control.nonneg (h : Control S d B n A) : 0 ≤ B := (h.bound 0).1

theorem Control.mono (h : Control S d B n A) (h' : B ≤ D) : Control S d D n A := by
  induction n generalizing A with
  | zero => rw [Control];exact fun k => (h.bound k).mono h'
  | succ n ih => rw [Control]; exact ⟨ih h.down,fun _ hv => ih (h.diff hv)⟩

theorem Control.add (h : Control S d B n A) (g : Control S d D n C) :
    Control S d (2*B+2*D) n (fun w i => A w i+C w i) := by
  induction n generalizing A C with
  | zero => rw [Control];exact fun k => (h.bound k).add (g.bound k)
  | succ n ih =>
    rw [Control]
    refine ⟨ih h.down g.down,fun v hv => ?_⟩
    rw [show delta d v (fun w i => A w i+C w i) =
      fun w i => delta d v A w i + delta d v C w i by funext w i;unfold delta;ring]
    exact ih (h.diff hv) (g.diff hv)

theorem Control.scale (h : Control S d B n A) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    Control S d B n (fun w i => c*A w i) := by
  induction n generalizing A with
  | zero => rw [Control]; exact fun k => (h.bound k).tint (f:=fun _ => c) (fun _ => hc)
  | succ n ih =>
    rw [Control]
    refine ⟨ih h.down,fun v hv => ?_⟩
    rw [show delta d v (fun w i => c*A w i) =
      fun w i => c*delta d v A w i by funext w i;unfold delta;ring]
    exact ih (h.diff hv)

theorem Control.move (h : Control S d B n A) (u : X × Y) :
    Control S d B n (Chive.move u A) := by
  induction n generalizing A with
  | zero => rw [Control]; exact fun k => (h.bound (k-u.1)).permute (Equiv.subRight u.2)
  | succ n ih =>
    rw [Control]
    refine ⟨ih h.down,fun v hv => ?_⟩
    rw [show delta d v (Chive.move u A) =
      Chive.move u (delta d v A) by funext w i;unfold delta Chive.move;rw [sub_right_comm]]
    exact ih (h.diff hv)

theorem Control.append (h : Control S d B n A) {P : X × Y → J → ℂ}
    (g : Control S d B n P) :
    Control S d (2*B) n (fun w => Sum.elim (A w) (P w)) := by
  induction n generalizing A P with
  | zero => rw [Control];exact fun k => (h.bound k).append (g.bound k)
  | succ n ih =>
    rw [Control]
    refine ⟨ih h.down g.down,fun v hv => ?_⟩
    rw [show delta d v (fun w => Sum.elim (A w) (P w)) =
      fun w => Sum.elim (delta d v A w) (delta d v P w) by funext w i;cases i <;> rfl]
    exact ih (h.diff hv) (g.diff hv)

end Chive
end Moat
