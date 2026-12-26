module

public import Moat.LakeWider

/-! # Shell thickness versus the narrow angular aperture
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace LakeTip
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


theorem ratio (p : Zone x z) (hH : 1 ≤ H) (hd : 0 < δ) (he : 𝒆 ≤ d)
    (hb : 0 < b) (h₀ : H ≤ b^2*δ*z) : √𝒉/√d ≤ b*x*z := by
  have hx := p.pos
  have hz := p.zpos
  have hu := (Crest.width_pos p hd).trans_le he
  have hh := depth_pos p hH
  rw [div_le_iff₀ (by positivity),sqrt_le_iff,mul_pow,sq_sqrt hu.le]
  refine ⟨by positivity,le_trans ?_ (mul_le_mul_of_nonneg_left he (sq_nonneg _))⟩
  rw [depth,angular]
  field_simp
  linarith only [h₀,mul_le_mul_of_nonneg_left
    (le_self_pow₀ p.one (by decide : (4:ℕ) ≠ 0)) (by positivity : 0 ≤ b^2*δ)]

theorem joint (p : Zone x z) (hH : 1 ≤ H) (hd : 0 < δ) (hd' : δ ≤ 1) (he : 𝒆 ≤ d) :
    δ*x^2 ≤ √d*√𝒉 := by
  have hx := p.pos
  have hz := p.zpos
  have hu := (Crest.width_pos p hd).trans_le he
  have hh := depth_pos p hH
  rw [←sqrt_mul hu.le]
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [sq_sqrt (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he hh.le)
  rw [depth,angular]
  field_simp
  linarith only [hd',hH]

theorem large (p : Zone x z) (hR : 8 ≤ R) :
    √(𝒓/8) = √(R/8)*x*z ∧ x*z ≤ √(𝒓/8) := by
  have hx := p.pos
  have hz := p.zpos
  rw [show 𝒓/8=R/8*x^2*z^2 by ring,sqrt_mul (by positivity),
    sqrt_mul (by positivity),sqrt_sq hz.le,sqrt_sq hx.le]
  refine ⟨rfl,mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hx.le ?_) hz.le⟩
  exact one_le_sqrt.mpr (by linarith only [hR])

end LakeTip
end Moat
