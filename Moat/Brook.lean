module

public import Moat.ShoalChoice

/-! # Auxiliary radii for the error on the small arcs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Brook
open Moat.Chords Moat.Cloud Moat.Across Moat.Spectral
open Moat.Dual Moat.Aperture Moat.Record Moat.Side Moat.Ascent Moat.Crest
variable {L N j n : ℕ} [NeZero L] {ψ : Wave (Site L)}
    {x z C H M R B δ d h t r θ τ α b a m ε ξ u v w A K μ : ℝ}
local notation "𝑉" => volume L
local notation "𝑆" => (x^4*volume L)
local notation "𝑨" => angular M x z
local notation "𝒆" => angular δ x z
local notation "𝒉" => depth H x z
local notation "𝒘" => Ascent.width x z
local notation "𝒓" => (R*x^2*z^2)


open Moat.LakeTip Moat.Shoal
local notation "𝜇" => (a*x*z)
local notation "𝑗" => ⌈z^4⌉₊
local notation "𝑋" => (x*z)

theorem root (p : Zone x z) (hR : 0 < R) :
    √𝒓 = √R*x*z ∧ √𝒘 = x/z := by
  have hx := p.pos
  have hz := p.zpos
  rw [sqrt_mul (by positivity),sqrt_mul hR.le,sqrt_sq hx.le,sqrt_sq hz.le,
    Ascent.width,sqrt_div (sq_nonneg _),sqrt_sq hx.le,sqrt_sq hz.le]
  exact ⟨rfl,rfl⟩

theorem length (p : Zone x z) : √𝑗+1 ≤ 3*z^2 ∧ (𝑗:ℝ) ≤ 4*z^4 := by
  have h := Patchwork.length p.one
  refine ⟨by linarith only [h,one_le_pow₀ p.one (n:=2)],?_⟩
  have e := pow_le_pow_left₀ (sqrt_nonneg _) h 2
  rw [sq_sqrt (by positivity)] at e
  linarith only [e]

theorem span (p : Zone x z) (hR : 8 ≤ R) : 𝒘 ≤ 𝒓 ∧ 2*x^4 ≤ 𝒓*𝒘 := by
  have hx := p.pos
  have hz := p.zpos
  unfold Ascent.width
  constructor
  · field_simp
    nlinarith only [one_le_pow₀ p.one (n:=4),hR]
  field_simp
  linarith

theorem low (p : Zone x z) (hR : 8 ≤ R) (hδ : 0 < δ)
    (hh : H ≤ δ*z) (he : 𝒆 ≤ d) : 𝒉 ≤ 𝒓*d := by
  have hx := p.pos
  have hz := p.zpos
  have hr : x^2*z^2 ≤ 𝒓 := by
    rw [mul_assoc R]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  refine le_trans ?_ (mul_le_mul hr he (Crest.width_pos p hδ).le ((by positivity : 0 < x^2*z^2).le.trans hr))
  rw [angular,depth]
  field_simp
  linarith only [hh,mul_le_mul_of_nonneg_left (le_self_pow₀ p.one (by decide : 4 ≠ 0)) hδ.le]

end Brook
end Moat
