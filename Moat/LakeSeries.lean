module

public import Moat.LakeAnnulus

/-! # Uniform bound for the discarded annuli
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


theorem annulus (p : Low ψ N C x z) (hH : 1 ≤ H) (hd : 0 < δ) (hd' : δ ≤ 1) (he : 𝒆 ≤ d)
    (hR : 8 ≤ R) (hb : 0 < b) (h₀ : C ≤ b*δ*z) (h₁ : H ≤ b^2*δ*z) (h₂ : H ≤ b*z)
    (hr : C ≤ b*√(R/8)) (hj : √j ≤ 2*z^2) :
    Opposite.annulusCost ψ N j d 𝒉 / √(𝒓/8) ≤ 10^53*b*𝑆 := by
  have hx := p.pos
  have hz := p.zpos
  have hv := volume_pos L
  have hu := (mul_pos hx hz).trans_le (large p.toZone hR).2
  rw [div_le_iff₀ hu,Opposite.annulusCost,seriesCost]
  linarith only [first p hH hR hb h₂,second p hH hd he hR hb h₁,third p hR hr hj,
    fourth p hH hd hd' he hR hb h₀,show 0 ≤ b*𝑆*√(𝒓/8) by positivity]

end LakeTip
end Moat
