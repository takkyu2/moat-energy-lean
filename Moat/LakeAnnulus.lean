module

public import Moat.LakeRatio

/-! # The normal and commutator terms of the total momentum annuli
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


theorem first (p : Low ψ N C x z) (hH : 1 ≤ H) (hR : 8 ≤ R)
    (hb : 0 < b) (h₀ : H ≤ b*z) :
    √𝑉*𝒉*√N ≤ 2*b*𝑆*√(𝒓/8) := by
  have hx := p.pos
  have hz := p.zpos
  have hv := volume_pos L
  have hh := depth_pos p.toZone hH
  refine (mul_le_mul_of_nonneg_left p.particles (by positivity)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left (large p.toZone hR).2 (by positivity)))
  rw [show √𝑉*𝒉*(2*x^2*√𝑉)=2*x^2*𝒉*𝑉 by
    linear_combination (2*x^2*𝒉)*sq_sqrt hv.le,depth]
  field_simp
  linarith only [h₀,mul_le_mul_of_nonneg_left (le_self_pow₀ p.one
    (by decide : (2:ℕ) ≠ 0)) hb.le]

theorem second (p : Low ψ N C x z) (hH : 1 ≤ H) (hd : 0 < δ) (he : 𝒆 ≤ d)
    (hR : 8 ≤ R) (hb : 0 < b) (h₀ : H ≤ b^2*δ*z) :
    √(N/d)*√𝒉*√N ≤ 2*b*𝑆*√(𝒓/8) := by
  have hx := p.pos
  have hz := p.zpos
  have hv := volume_pos L
  rw [sqrt_div (Nat.cast_nonneg _),show √N/√d*√𝒉*√N = √𝒉/√d*N by
    linear_combination (√𝒉/√d)*sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)]
  refine (mul_le_mul (ratio p.toZone hH hd he hb h₀) p.count
    (by positivity) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (large p.toZone hR).2 (by positivity))
  exact le_of_eq (by ring)

theorem third (p : Low ψ N C x z) (hR : 8 ≤ R) (hr : C ≤ b*√(R/8))
    (hj : √j ≤ 2*z^2) :
    √𝑉*(√j*√(kinetic ψ)) ≤ 2*b*𝑆*√(𝒓/8) := by
  have hx := p.pos
  have hz := p.zpos
  have hv := volume_pos L
  have hc := p.coeff
  rw [(large p.toZone hR).1,show √𝑉*(√j*√(kinetic ψ)) =
    √j*(√(kinetic ψ)*√𝑉) by ring]
  refine (mul_le_mul hj p.root (by positivity) (by positivity)).trans ?_
  field_simp
  linarith only [hr]

theorem fourth (p : Low ψ N C x z) (hH : 1 ≤ H) (hd : 0 < δ) (hd' : δ ≤ 1) (he : 𝒆 ≤ d)
    (hR : 8 ≤ R) (hb : 0 < b) (h₀ : C ≤ b*δ*z) :
    √(N/d)*√(kinetic ψ)*(4/√𝒉) ≤ 8*b*𝑆*√(𝒓/8) := by
  have hx := p.pos
  have hz := p.zpos
  have hv := volume_pos L
  have hc := p.coeff
  have hu := joint p.toZone hH hd hd' he
  rw [sqrt_div (Nat.cast_nonneg _),show √N/√d*√(kinetic ψ)*(4/√𝒉) =
    4*(√(kinetic ψ)*√N)/(√d*√𝒉) by ring]
  refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ 4*(√(kinetic ψ)*√N))
    (by positivity : 0 < δ*x^2) hu).trans ?_
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left p.product
    (by norm_num : (0:ℝ) ≤ 4)) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (large p.toZone hR).2 (by positivity))
  field_simp
  linarith only [h₀,mul_le_mul_of_nonneg_left (le_self_pow₀ p.one
    (by decide : (2:ℕ) ≠ 0)) (show 0 ≤ b*δ by positivity)]

end LakeTip
end Moat
