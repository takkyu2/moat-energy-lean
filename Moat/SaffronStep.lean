module

public import Moat.TrayReciprocal
public import Moat.TrayPath

/-! # Mixed finite differences along arbitrary allowed shifts, extending Tray.Step
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Saffron

open Moat.Tray (Sq Ball Quadratic sq_quad ball_quad sq_add allowance allowance_pos)
variable {X : Type} [AddCommGroup X] {Dir : X → Prop}
    {I J : Type} [Fintype I] [Fintype J] {x y z u v : X} {n : ℕ} {a b d t B C D σ : ℝ}
    {E F G : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G]
    {A : X → E} {R : X → F} {P : E → Prop} {Q : F → Prop}
    {f g : X → ℝ} {M : X → I → ℝ}
def shift (d : ℝ) (u : X) (A : X → E) (x : X) :=
  (1/d) • (A x - A (x-u))

def Reach (Dir : X → Prop) : ℕ → X → X → Prop
  | 0,x,y => y = x
  | n+1,x,y => Reach Dir n x y ∨ ∃ u, Dir u ∧ Reach Dir n (x-u) y

theorem here (n : ℕ) (x : X) : Reach Dir n x x := by
  induction n with
  | zero => rfl
  | succ n ih => exact Or.inl ih

def At (Dir : X → Prop) (d : ℝ) (P : E → Prop) : ℕ → (X → E) → X → Prop
  | 0,A,x => P (A x)
  | n+1,A,x => At Dir d P n A x ∧ ∀ u, Dir u → At Dir d P n A (x-u) ∧ At Dir d P n (shift d u A) x

theorem At.drop (h : At Dir d P (n+1) A x) : At Dir d P n A x := h.1
theorem At.walk (h : At Dir d P (n+1) A x) (hu : Dir u) : At Dir d P n A (x-u) := (h.2 u hu).1
theorem At.diff (h : At Dir d P (n+1) A x) (hu : Dir u) :
    At Dir d P n (shift d u A) x := (h.2 u hu).2

theorem At.point (h : At Dir d P n A x) : P (A x) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.drop

theorem At.value (h : At Dir d P n A x) (hy : Reach Dir n x y) : P (A y) := by
  induction n generalizing x with
  | zero => rw [show y = x from hy]; exact h.point
  | succ n ih =>
    rcases hy with hy|⟨u,hu,hy⟩
    · exact ih h.drop hy
    exact ih (h.walk hu) hy

theorem At.mono {S : E → Prop} (h : At Dir d P n A x) (he : ∀ v, P v → S v) :
    At Dir d S n A x := by
  induction n generalizing A x with
  | zero => exact he _ h
  | succ n ih => exact ⟨ih h.drop,fun _ hu => ⟨ih (h.walk hu),ih (h.diff hu)⟩⟩

theorem At.map (h : At Dir d P n A x) (f : E → F)
    (hd : ∀ v w, f ((1/d) • (v-w)) = (1/d) • (f v-f w))
    (he : ∀ v, P v → Q (f v)) : At Dir d Q n (fun y => f (A y)) x := by
  induction n generalizing A x with
  | zero => exact he _ h
  | succ n ih =>
    refine ⟨ih h.drop,fun u hu => ⟨ih (h.walk hu),?_⟩⟩
    rw [show shift d u (fun y => f (A y)) = (fun y => f (shift d u A y)) by
      funext y;exact (hd ..).symm]
    exact ih (h.diff hu)

theorem At.const {v : E} (hv : P v) (hp : P 0) (d : ℝ) (n : ℕ) (x : X) :
    At Dir d P n (fun _ => v) x := by
  induction n generalizing v x with
  | zero => exact hv
  | succ n ih =>
    refine ⟨ih hv _,fun u hu => ⟨ih hv _,?_⟩⟩
    rw [show shift d u (fun _ => v) = (fun _ => 0) by funext; simp [shift]]
    exact ih hp _

theorem At.slide (h : At Dir d P n A (x-u)) :
    At Dir d P n (fun y => A (y-u)) x := by
  induction n generalizing x A with
  | zero => exact h
  | succ n ih =>
    refine ⟨ih h.drop,fun v hv => ⟨?_,?_⟩⟩
    · exact ih (by rw [sub_right_comm];exact h.walk hv)
    rw [show shift d v (fun y => A (y-u)) = fun y => shift d v A (y-u) by
      funext y;unfold shift;rw [sub_right_comm]]
    exact ih (h.diff hv)

theorem Reach.move (hy : Reach Dir n x y) (u : X) : Reach Dir n (x-u) (y-u) := by
  induction n generalizing x with
  | zero => exact congrArg (·-u) (show y = x from hy)
  | succ n ih =>
    rcases hy with hy|⟨v,hv,hy⟩
    · exact Or.inl (ih hy)
    exact Or.inr ⟨v,hv,by rw [sub_right_comm];exact ih hy⟩

theorem At.congr {A' : X → E} (h : At Dir d P n A x)
    (he : ∀ y, Reach Dir n x y → A y = A' y) : At Dir d P n A' x := by
  induction n generalizing x A A' with
  | zero =>
    change P (A' x)
    rw [←he _ (here ..)]
    exact h
  | succ n ih =>
    refine ⟨ih h.drop (fun y hy => he _ (.inl hy)),fun u hu => ⟨?_,?_⟩⟩
    · exact ih (h.walk hu) (fun y hy => he _ (.inr ⟨u,hu,hy⟩))
    refine ih (h.diff hu) ?_
    intro y hy
    have hy' := hy.move u
    rw [shift,shift,he y (.inl hy),he (y-u) (.inr ⟨u,hu,hy'⟩)]

theorem At.vanish (hp : P 0) (he : ∀ y, Reach Dir n x y → A y = 0) (d : ℝ) :
    At Dir d P n A x :=
  (At.const (Dir:=Dir) hp hp d n x).congr (fun y hy => (he y hy).symm)

theorem At.add {A' : X → E} {P' T : E → Prop}
    (h : At Dir d P n A x) (h' : At Dir d P' n A' x)
    (he : ∀ v w, P v → P' w → T (v+w)) : At Dir d T n (fun y => A y+A' y) x := by
  induction n generalizing x A A' with
  | zero => exact he _ _ h h'
  | succ n ih =>
    refine ⟨ih h.drop h'.drop,fun u hu => ⟨ih (h.walk hu) (h'.walk hu),?_⟩⟩
    rw [show shift d u (fun y => A y+A' y) = fun y => shift d u A y+shift d u A' y by
      funext y; unfold shift;rw [add_sub_add_comm,smul_add]]
    exact ih (h.diff hu) (h'.diff hu)

theorem At.shorter {m : ℕ} (h : At Dir d P n A x) (hm : m ≤ n) : At Dir d P m A x := by
  induction hm with
  | refl => exact h
  | step _ ih => exact ih h.drop

end Saffron
end Moat
