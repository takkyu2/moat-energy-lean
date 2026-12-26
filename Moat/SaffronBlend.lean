module

public import Moat.SaffronPath
public import Moat.DillBlend

/-! # Mixed differences of a doubly smoothed packet via evaluation by a linear functional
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
    {M : X → I → ℝ}

open Moat.Chords Moat.Atlas
open Moat.Skein (Short Ax short_phase)
open Moat.Tray (short_move)
variable {L : ℕ} [NeZero L] {ρ χ : X → Site L} {p q k : Site L}
    {Z : Finset (Site L)} {w : ℝ} {m : ℕ} {W : Site L → I → ℝ}

open Moat.Tray (level level_succ)
theorem At.all {ι : Type} {p : ι → E → Prop} (h : ∀ i, At Dir d (p i) n A x) :
    At Dir d (fun a => ∀ i, p i a) n A x := by
  induction n generalizing x A with
  | zero => exact fun i => h i
  | succ n ih =>
    exact ⟨ih (fun i => (h i).drop),fun u hu =>
      ⟨ih (fun i => (h i).walk hu),ih (fun i => (h i).diff hu)⟩⟩

theorem At.pull (f : E →ₗ[ℝ] F) (h : At Dir d Q n (fun y => f (A y)) x) :
    At Dir d (fun v => Q (f v)) n A x := by
  induction n generalizing x A with
  | zero => exact h
  | succ n ih =>
    refine ⟨ih h.drop,fun u hu => ⟨ih (h.walk hu),ih ?_⟩⟩
    simp only [shift,map_smul,map_sub]
    exact h.diff hu

def sample (Z : Finset (Site L)) (n : ℕ) (k : Site L) : (Site L → ℝ) →ₗ[ℝ] ℝ where
  toFun f := level Z f n k
  map_add' f g := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih => simp only [level_succ,ih,sum_add_distrib,add_div]
  map_smul' c f := by
    simp only [RingHom.id_apply,smul_eq_mul]
    induction n generalizing k with
    | zero => rfl
    | succ n ih => simp only [level_succ,ih,←mul_sum,←mul_div_assoc]

def evalAt (b : E) : (E →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ where
  toFun a := a b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem blend (hw : 0 < w) (hw' : w ≤ 1) (hd : 0 < d) (hh : 64 ≤ d*(w*L))
    {F : Site L → Site L → ℝ} (h : ∀ k l, (F k l)^2 ≤ B)
    (hp : Path Dir ρ) (hq : Path Dir χ) (n : ℕ) (x : X) :
    At Dir d (Sq (4^n*B)) n (fun y =>
      Dill.blend (Cloud.part L w) n F (ρ y) (χ y)) x := by
  let Z := Cloud.part L w
  let P := fun f : Site L → ℝ => ∀ k, Sq B (f k)
  let T := fun y => sample Z n (ρ y)
  let U := fun y k => level Z (F k) n (χ y)
  have ht : At Dir d (fun a : (Site L → ℝ) →ₗ[ℝ] ℝ => ∀ f : {f // P f}, Sq B (a f.val)) n T x := by
    refine At.all (p:=fun (f : {f // P f}) (a : (Site L → ℝ) →ₗ[ℝ] ℝ) => Sq B (a f.val)) ?_
    intro f
    exact At.pull (A:=T) (Q:=Sq B) (evalAt f.val)
      (regular_level hw hw' hd hh f.property hp n x)
  have hu : At Dir d P n U x := by
    refine At.all (p:=fun k (v : Site L → ℝ) => Sq B (v k)) ?_
    intro k
    exact At.pull (A:=U) (Q:=Sq B) (LinearMap.proj k) (regular_level hw hw' hd hh (h k) hq n x)
  refine At.product sq_quad ((sq_nonneg _).trans (h 0 0)) ht hu (fun a b => a b)
    (fun _ b ha hb => ha ⟨b,hb⟩) ?_
  intro v v' a a'
  simp only [LinearMap.smul_apply,LinearMap.sub_apply,map_smul,map_sub,smul_eq_mul]
  ring

end Saffron
end Moat
