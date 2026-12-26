module

public import Moat.TrayStep

/-! # Congruence on a stencil and exact conversion to the Fourier quota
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

theorem At.slide (h : At d P n A (x-u)) :
    At d P n (fun y => A (y-u)) x := by
  induction n generalizing x A with
  | zero => exact h
  | succ n ih =>
    refine ⟨ih h.drop,fun v hv => ⟨?_,?_⟩⟩
    · exact ih (by rw [sub_right_comm];exact h.walk hv)
    rw [show shift d v (fun y => A (y-u)) = fun y => shift d v A (y-u) by
      funext y;unfold shift;rw [sub_right_comm]]
    exact ih (h.diff hv)

theorem Reach.move (hy : Reach n x y) (u : Index L) : Reach n (x-u) (y-u) := by
  induction n generalizing x with
  | zero => exact congrArg (·-u) (show y = x from hy)
  | succ n ih =>
    rcases hy with hy|⟨v,hv,hy⟩
    · exact Or.inl (ih hy)
    exact Or.inr ⟨v,hv,by rw [sub_right_comm];exact ih hy⟩

theorem At.congr {A' : Index L → E} (h : At d P n A x)
    (he : ∀ y, Reach n x y → A y = A' y) : At d P n A' x := by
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

theorem At.vanish (hp : P 0) (he : ∀ y, Reach n x y → A y = 0) (d : ℝ) :
    At d P n A x :=
  (At.const hp hp d n x).congr (fun y hy => (he y hy).symm)

theorem At.add {A' : Index L → E} {P' T : E → Prop}
    (h : At d P n A x) (h' : At d P' n A' x)
    (he : ∀ v w, P v → P' w → T (v+w)) : At d T n (fun y => A y+A' y) x := by
  induction n generalizing x A A' with
  | zero => exact he _ _ h h'
  | succ n ih =>
    refine ⟨ih h.drop h'.drop,fun u hu => ⟨ih (h.walk hu) (h'.walk hu),?_⟩⟩
    rw [show shift d u (fun y => A y+A' y) = fun y => shift d u A y+shift d u A' y by
      funext y; unfold shift;rw [add_sub_add_comm,smul_add]]
    exact ih (h.diff hu) (h'.diff hu)

def Ball (B : ℝ) (v : I → ℝ) := ∑ i, (v i)^2 ≤ B

def toSymbol (A : Index L → I → ℝ) : Symbol L I := fun w i => (A w i:ℂ)

theorem regular {A : Index L → I → ℝ} {U : Index L → ℝ}
    (h : ∀ x, At d (Ball (U x)) n A x)
    (hq : ∀ k, ∑ p, ∑ q, U (k,p,q) ≤ B) : Regular d B n (toSymbol A) := by
  induction n generalizing A with
  | zero =>
    rw [Regular]
    intro k
    refine le_trans ?_ (hq k)
    refine sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
    simpa only [toSymbol,Complex.norm_real,Real.norm_eq_abs,sq_abs,Ball] using
      (h (k,p,q)).point
  | succ n ih =>
    rw [Regular]
    refine ⟨ih (fun x => (h x).drop),fun u hu => ?_⟩
    rw [show delta d u (toSymbol A) = toSymbol (shift d u A) by
      funext x i
      simp only [delta,toSymbol,shift,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
        Complex.ofReal_mul,Complex.ofReal_sub]]
    exact ih (fun x => (h x).diff hu)

end Tray
end Moat
