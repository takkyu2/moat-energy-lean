module

public import Moat.SaffronEnergy

/-! # Mixed difference bounds for the four-body kinetic factor on a live stencil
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
theorem energy (hρ : Path Dir ρ) (hχ : Path Dir χ) (hτ : Path Dir τ) (hν : Path Dir ν)
    (hd : 0 < d) (hs : step L ≤ d) (hσ : step L/d ≤ σ)
    (ht : 32*n*step L ≤ σ) (hv : Reach Dir n x v) (hl : σ^2 ≤ 𝒮 v) :
    At Dir d (Sq (4*𝑴)) n (dispersion ρ) x ∧
      At Dir d (Sq (constant n * (𝑴/8)^2)) n 𝒮 x := by
  have hh : σ^2 ≤ 𝑴 := le_max_left _ _
  have ha : 0 ≤ 𝑴 := (sq_nonneg _).trans hh
  have hst := step_pos L
  have he (f : X → Site L) (hf : Path Dir f) (hm : ∀ y, height (f y)^2 ≤ 𝒮 y) :
      At Dir d (Sq (4*𝑴)) n (dispersion f) x := by
    apply band hd hs hf (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by positivity) hσ 2).trans hh) (by norm_num))
    exact fun y hy => (hm y).trans (((active hρ hχ hτ hν ht hv hl hy).2).trans (by linarith only [ha]))
  have hm := components (ρ:=ρ) (χ:=χ) (τ:=τ) (ν:=ν)
  have h₁ := he _ hρ (fun y => (hm y).1)
  have h₂ := he _ hχ (fun y => (hm y).2.1)
  have h₃ := he _ hτ (fun y => (hm y).2.2.1)
  have h₄ := he _ hν (fun y => (hm y).2.2.2)
  refine ⟨h₁,?_⟩
  have h₅ := ((h₁.times h₁).plus (h₂.times h₂)).plus ((h₃.times h₃).plus (h₄.times h₄))
  refine (h₅.sq_up ?_).congr ?_
  · rw [constant]
    linarith only [show 0 ≤ 4^n * (𝑴)^2 by positivity]
  intro y _
  simp only [square,height,sq_abs,dispersion,←sq,add_assoc]

theorem factor (hρ : Path Dir ρ) (hχ : Path Dir χ) (hτ : Path Dir τ) (hν : Path Dir ν)
    (hd : 0 < d) (hs : step L ≤ d) (hσ : step L/d ≤ σ)
    (ht : 32*n*step L ≤ σ) (hv : Reach Dir n x v) (hl : σ^2 ≤ 𝒮 v) :
    At Dir d (Sq (factorCost n/𝑴)) n (fun y => dispersion ρ y * (𝒮 y)⁻¹) x := by
  have hp := (div_pos (step_pos L) hd).trans_le hσ
  have hx : 0 < 𝑴 := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨h₁,h₂⟩ := energy hρ hχ hτ hν hd hs hσ ht hv hl
  have hi := At.inverse (by positivity : 0 < 𝑴/8)
    (by unfold constant; positivity : 0 ≤ constant n) h₂ (fun y hy => (active hρ hχ hτ hν ht hv hl hy).1)
  exact (h₁.times hi).sq_up (le_of_eq (by unfold factorCost;field_simp;ring))

end Saffron
end Moat
