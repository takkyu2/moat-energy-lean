module

public import Moat.SaffronPhase
public import Moat.GinkgoProp
public import Moat.TrayPropagator

/-! # Comparison of four kinetic energies across a mixed difference stencil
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
theorem gain_sq (hp : Path Dir ρ) (hy : Reach Dir n x y) :
    height (ρ x)^2 ≤ 2*height (ρ y)^2+2*(4*n*step L)^2 ∧
      height (ρ y)^2 ≤ 2*height (ρ x)^2+2*(4*n*step L)^2 := by
  obtain ⟨h,g⟩ := shell_move hp hy
  exact ⟨(pow_le_pow_left₀ (height_nonneg _) h 2).trans (sq_add le_rfl le_rfl),
    (pow_le_pow_left₀ (height_nonneg _) g 2).trans (sq_add le_rfl le_rfl)⟩


theorem compare (hρ : Path Dir ρ) (hχ : Path Dir χ) (hτ : Path Dir τ) (hν : Path Dir ν)
    (hs : 32*n*step L ≤ σ) (hy : Reach Dir n x y) :
    𝒮 x ≤ 2*𝒮 y+σ^2/8 ∧ 𝒮 y ≤ 2*𝒮 x+σ^2/8 := by
  have ht := step_pos L
  have he := pow_le_pow_left₀ (by positivity) hs 2
  obtain ⟨h₁,h₂⟩ := gain_sq hρ hy
  obtain ⟨k₁,k₂⟩ := gain_sq hχ hy
  obtain ⟨q₁,q₂⟩ := gain_sq hτ hy
  obtain ⟨r₁,r₂⟩ := gain_sq hν hy
  simp only [square]
  constructor
  · linarith only [he,h₁,k₁,q₁,r₁]
  linarith only [he,h₂,k₂,q₂,r₂]

theorem active (hρ : Path Dir ρ) (hχ : Path Dir χ) (hτ : Path Dir τ) (hν : Path Dir ν)
    (hs : 32*n*step L ≤ σ) (hv : Reach Dir n x v) (hl : σ^2 ≤ 𝒮 v)
    (hy : Reach Dir n x y) :
    𝑴/8 ≤ 𝒮 y ∧ 𝒮 y ≤ 3*𝑴 := by
  have hh := (compare hρ hχ hτ hν hs hv).2
  obtain ⟨h,g⟩ := compare hρ hχ hτ hν hs hy
  have hu : σ^2 ≤ 𝑴 := le_max_left _ _
  have ht : 𝒮 x ≤ 𝑴 := le_max_right _ _
  constructor
  · rw [div_le_iff₀ (by norm_num)]
    exact max_le (by linarith only [hl,hh,h,sq_nonneg σ])
      (by linarith only [hl,hh,h,sq_nonneg σ])
  linarith only [g,hu,ht,sq_nonneg σ]

omit [AddCommGroup X] [NeZero L] in
theorem components (x : X) :
    height (ρ x)^2 ≤ 𝒮 x ∧ height (χ x)^2 ≤ 𝒮 x ∧ height (τ x)^2 ≤ 𝒮 x ∧
      height (ν x)^2 ≤ 𝒮 x := by
  simp only [square]
  have h₁ := sq_nonneg (height (ρ x))
  have h₂ := sq_nonneg (height (χ x))
  have h₃ := sq_nonneg (height (τ x))
  have h₄ := sq_nonneg (height (ν x))
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end Saffron
end Moat
