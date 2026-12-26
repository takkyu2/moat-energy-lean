module

public import Moat.SaffronFactor

/-! # Uniform bounds on the clipped quartet coefficient, including stencils crossing zero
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

open Moat.Ginkgo (prop square)
open Moat.Tray (constant factorCost premium)
variable {τ ν : X → Site L}
local notation "𝒮" => (fun y => square (ρ y) (χ y) (τ y) (ν y))
local notation "𝑷" => (fun y => prop σ (ρ y) (χ y) (τ y) (ν y))
local notation "𝑴" => (max (σ^2) (square (ρ x) (χ x) (τ x) (ν x)))

local notation "𝑽" => volume L
local notation "𝒂" => (3*(L:ℝ)*𝑽)
theorem propagate (hρ : Path Dir ρ) (hχ : Path Dir χ) (hτ : Path Dir τ) (hν : Path Dir ν)
    (hd : 0 < d) (hs : step L ≤ d) (hσ : step L/d ≤ σ) (ht : 32*n*step L ≤ σ)
    (hc : ∀ y, M y ≠ 0 → σ^2 ≤ 𝒮 y)
    (h : At Dir d (Ball B) n M x) :
    At Dir d (Ball (premium n*B/𝒂^2 * 𝑷 x)) n
      (fun y i => g (momentum (ρ y))/𝒂 * 𝑷 y * M y i) x := by
  by_cases hl : ∃ v, Reach Dir n x v ∧ M v ≠ 0
  · obtain ⟨v,hv,he⟩ := hl
    have h₁ := factor hρ hχ hτ hν hd hs hσ ht hv (hc v he)
    refine (((h₁.factor h).scale_vector (1/𝒂)).ball_up ?_).congr ?_
    · exact le_of_eq (by simp only [premium,prop];ring)
    intro y _
    funext i
    by_cases hm : M y = 0
    · simp [hm]
    simp only [dispersion,prop,max_eq_right (hc y hm)]
    ring
  have hb := ball_pos h
  have hp := Tray.premium_pos n
  refine At.vanish ?_ ?_ d
  · simp only [Ball,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),sum_const_zero]
    unfold prop square
    positivity
  intro y hy
  have hm : M y = 0 := by by_contra hn;exact hl ⟨y,hy,hn⟩
  funext i
  simp only [hm,Pi.zero_apply,mul_zero]

end Saffron
end Moat
