module

public import Moat.SprigMotion

/-! # Discrete product bounds with the plane-wave carrier
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Sprig
open Moat.Graft Moat.Bath
variable {X : Type} [Fintype X] {V : Pair X} {T : Triple X}
    {B R : ℕ} [NeZero B] {x y : Site B} {t n a b d g h v : ℝ}


open Moat.Quartet
variable {m : X → ℂ} {f : Pair X} {U : Triple X} {H J E S D C : ℝ}
variable {f : Pair (Site B)} {T : Triple (Site B)} {m : Site B → ℂ}
    {A : Four (Site B)}

theorem leading (hm : ∀ i, ‖m i‖ = t) (hg : stencil m x = 0)
    (hw : ∀ y, adjacent x y → weight (f y - f x) ≤ D)
    (ht : Sym3 T) (hs : ∀ i, square (T i) ≤ H) :
    cube (stencil (row m f T) x) ≤ 576*t^2*D*H := by
  let W := row m (fun _ => f x) T
  have he : stencil W x = 0 := by
    funext j k l
    trans stencil m x * (f x j + f x k + f x l) * T j k l
    · simp only [W,row,stencil,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
      ring
    rw [hg,zero_mul,zero_mul];rfl
  refine le_trans (frozen (W:=W) (D:=12*t^2*D*H) ?_ rfl
    (show cube (stencil W x) ≤ 0 by simp [he,cube,square,weight])) (by linarith)
  intro y hy
  have h₀ : row m f T y - W y = row m (fun _ => f y - f x) T y := by
    funext j k l
    simp only [row,W,Pi.sub_apply];ring
  rw [h₀]
  have hp : 0 ≤ H := le_trans (by unfold square weight;positivity) (hs x)
  exact (attached hm ht hs _ y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw y hy) (by positivity)) hp)

theorem side (hm : ∀ i, ‖m i‖ = t) (hf : Sym f) (hw : ∀ i, weight (f i) ≤ S)
    (hd : ∀ y, adjacent x y → weight (f y - f x) ≤ D)
    (hs : ∀ i, square (T i) ≤ H) (he : square (stencil T x) ≤ E) :
    cube (stencil (branch m f T) x) ≤ 48*(t^2*D*H)+2*(12*t^2*S*E) := by
  let W : Four (Site B) := fun y => outer m f x (T y)
  have h₀ : 0 ≤ S := le_trans (by unfold weight;positivity) (hw x)
  have h₁ : stencil W x = outer m f x (stencil T x) := by
    funext j k l
    simp only [W,outer,stencil,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  refine frozen (W:=W) ?_ rfl ?_
  · intro y hy
    have h₂ : branch m f T y - W y = spray (fun j => m j * (f y - f x) j) (T y) := by
      funext j k l
      simp only [branch,row,outer,W,spray,Pi.sub_apply,hf j x,hf j y]
      ring
    rw [h₂,spray_sum,weight_mul hm]
    have h₃ : 0 ≤ D := le_trans (by unfold weight;positivity) (hd y hy)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hd y hy) (sq_nonneg t)) (hs y)
      (by unfold square weight;positivity) (by positivity)
  rw [h₁]
  exact (outer_le hm hf hw x _).trans (mul_le_mul_of_nonneg_left he (by positivity))

end Sprig
end Moat
