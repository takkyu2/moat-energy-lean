module

public import Moat.SprigPrice

/-! # Cost of freezing the weight on the nearest neighbors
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

def adjacent (x y : Site B) : Prop :=
  y = x+ex B ∨ y = x-ex B ∨ y = x+ey B ∨ y = x-ey B

theorem transfer (h : ∀ y, adjacent x y → cube (A y) ≤ C) (h' : cube (A x) ≤ C) :
    cube (stencil A x) ≤ 24*C := by
  have h₁ := h _ (.inl rfl)
  have h₂ := h _ (.inr (.inl rfl))
  have h₃ := h _ (.inr (.inr (.inl rfl)))
  have h₄ := h _ (.inr (.inr (.inr rfl)))
  let a := A (x+ex B) + A (x-ex B)
  let b := a + A (x+ey B)
  let c := b + A (x-ey B)
  have ha : cube a ≤ 4*C :=
    (add _ _).trans (by linarith only [h₁,h₂])
  have hb : cube b ≤ 10*C :=
    (add a _).trans (by linarith only [ha,h₃])
  have hc : cube c ≤ 22*C :=
    (add b _).trans (by linarith only [hb,h₄])
  change cube ((1/2:ℂ) • c - A x) ≤ _
  rw [sub_eq_add_neg]
  refine (add _ _).trans ?_
  rw [neg,mul,norm_div,norm_one,Complex.norm_ofNat]
  linarith only [hc,h',nonneg (A x)]

theorem frozen {W : Four (Site B)} (h : ∀ y, adjacent x y → cube (A y - W y) ≤ D)
    (he : W x = A x) (hc : cube (stencil W x) ≤ C) :
    cube (stencil A x) ≤ 48*D+2*C := by
  have hd := (nonneg _).trans (h _ (.inl rfl))
  have hu := transfer (A:=fun y => A y - W y) h (by simpa [he,cube,square,weight] using hd)
  have hi : stencil A x = stencil (fun y => A y - W y) x + stencil W x := by
    simp only [stencil]
    module
  rw [hi]
  exact (add _ _).trans (by linarith only [hu,hc])

end Sprig
end Moat
