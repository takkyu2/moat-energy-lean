module

public import Moat.BrookScale

/-! # Root costs and particle count on the small arcs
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

theorem price (p : Low ψ N C x z) (hR : 8 ≤ R) (_ha : 0 < a)
    (h₁ : 6 ≤ a*√R) (h₂ : 3*√(√α) ≤ a) (h₃ : √R*√α ≤ a) :
    (√𝑗+1)*√𝒘*√(√α) ≤ 𝜇 ∧ √𝒓*√α ≤ 𝜇 ∧
    (√𝑗+1)*√N ≤ 𝜇*√𝒓*√𝑉 ∧ √(√α)*√N ≤ 𝜇*√𝒘*√𝑉 := by
  have hx := p.pos
  have hz := p.zpos
  have hv := volume_pos L
  obtain ⟨hr,hw⟩ := root p.toZone (show 0 < R by linarith)
  rw [hw,hr]
  have hl := (length p.toZone).1
  refine ⟨?_,?_,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl
      (div_pos hx hz).le) (sqrt_nonneg _)).trans ?_
    field_simp
    linarith only [h₂]
  · linarith only [mul_le_mul_of_nonneg_right h₃ (mul_pos hx hz).le]
  · refine (mul_le_mul hl p.particles (sqrt_nonneg _) (by positivity)).trans ?_
    field_simp
    linarith only [h₁]
  refine (mul_le_mul_of_nonneg_left p.particles (sqrt_nonneg _)).trans ?_
  field_simp
  linarith only [h₂,sqrt_nonneg (√α)]

theorem last (p : Low ψ N C x z) (hR : 8 ≤ R) (ha : 0 < a)
    (he : 𝒆 ≤ d) (hδ : 0 < δ) (hz' : 2 ≤ a*R*δ*z) :
    (N:ℝ) ≤ 𝜇*𝑉*(𝒓*d) := by
  have hx := p.pos
  have hz := p.zpos
  have hv := volume_pos L
  have hr : 0 < R := by linarith
  refine p.count.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 𝒓)) (by positivity)))
  rw [angular]
  field_simp
  linarith only [hz',mul_le_mul_of_nonneg_left
    (le_self_pow₀ p.one (by decide : 4 ≠ 0)) (show 0 ≤ a*R*δ by positivity)]

theorem shift (p : Zone x z) (hR : 0 < R)
    (he : (4*R^2*√R)*(x*z^9) ≤ H*a) :
    (𝑗:ℝ)*(𝒓^2*√𝒓) ≤ 𝒉*𝜇 := by
  have hx := p.pos
  have hz := p.zpos
  refine (mul_le_mul_of_nonneg_right (length p).2 (by positivity)).trans ?_
  rw [(root p hR).1,depth]
  field_simp
  linarith only [he]

end Brook
end Moat
