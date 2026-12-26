module

public import Moat.SaffronBlend
public import Moat.ChiveControl

/-! # From local real stencils to complex operator bounds at fixed total momentum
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

variable {Y : Type} [AddCommGroup Y] [Fintype Y] {S : X × Y → Prop}
    {U : X × Y → I → ℝ}

theorem control {P : X × Y → (I → ℝ) → Prop}
    (h : ∀ x, At S d (P x) n U x)
    (hc : ∀ (k : X) (A : Y → I → ℝ), (∀ v, P (k,v) (A v)) →
      Chive.Bound (fun v i => (A v i : ℂ)) B) :
    Chive.Control S d B n (fun w i => (U w i : ℂ)) := by
  induction n generalizing U with
  | zero =>
    rw [Chive.Control]
    exact fun k => hc k (fun v => U (k,v)) (fun v => (h _).point)
  | succ n ih =>
    rw [Chive.Control]
    refine ⟨ih (fun x => (h x).drop),fun u hu => ?_⟩
    have hh := ih (U:=shift d u U) (fun x => (h x).diff hu)
    unfold Chive.delta
    simpa only [shift,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Complex.ofReal_mul,
      Complex.ofReal_sub] using hh

theorem columns {P : X × Y → I → ℝ → Prop}
    (h : ∀ x i, At S d (P x i) n (fun w => U w i) x)
    (hc : ∀ (k : X) (A : Y → I → ℝ), (∀ v i, P (k,v) i (A v i)) →
      Chive.Bound (fun v i => (A v i : ℂ)) B) :
    Chive.Control S d B n (fun w i => (U w i : ℂ)) := by
  refine control (P:=fun x f => ∀ i, P x i (f i)) ?_ hc
  intro x
  refine At.all (p:=fun i (v : I → ℝ) => P x i (v i)) ?_
  intro i
  exact At.pull (A:=U) (Q:=P x i) (LinearMap.proj i) (h x i)

theorem blocks {P : X × Y → I → (J → ℝ) → Prop}
    {V : X × Y → I × J → ℝ}
    (h : ∀ x i, At S d (P x i) n (fun w j => V w (i,j)) x)
    (hc : ∀ (k : X) (A : Y → I × J → ℝ), (∀ v i, P (k,v) i (fun j => A v (i,j))) →
      Chive.Bound (fun v i => (A v i : ℂ)) B) :
    Chive.Control S d B n (fun w i => (V w i : ℂ)) := by
  refine control (P:=fun x f => ∀ i, P x i (fun j => f (i,j))) ?_ hc
  intro x
  refine At.all (p:=fun i (v : I × J → ℝ) => P x i (fun j => v (i,j))) ?_
  intro i
  let f : (I × J → ℝ) →ₗ[ℝ] (J → ℝ) :=
    { toFun := fun v j => v (i,j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact At.pull (A:=V) (Q:=P x i) f (h x i)

end Saffron
end Moat
