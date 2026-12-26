module

public import Moat.LakeSizes

/-! # The center price at the chosen scales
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


theorem cross (p : Low ψ N C x z) (e : Sizes C H M R B δ b z)
    (hj : (j:ℝ)+1 ≤ 5*z^4) (hl : escaped ψ N 𝒆 𝒉 ≤ allowance C H*𝑆) :
    Meadow.crossing ψ N j 𝒆 𝑨 𝒉 ≤ 10^29*b*𝑆 := by
  have hx := p.pos
  have hz := p.zpos
  have hv := volume_pos L
  have hb := e.small
  have ht := e.cap.trans e.major
  have hu : 𝒆 ≤ 𝑨 := by rw [angular,angular];gcongr
  have hf := wider p e.deep e.major hb e.logterm hj e.remainder
  have ha := above p e.pos hb e.inner (pow_le_pow_left₀ (Crest.width_pos p.toZone e.pos).le hu 2)
  have hc := toll_at p e.deep e.major hb e.toll e.radial le_rfl
  rw [Meadow.crossing]
  linarith only [hf,ha,hc,(leak p e hl).1,show 0 ≤ b*𝑆 by positivity]

theorem axis (p : Low ψ N C x z) (e : Sizes C H M R B δ b z)
    (hd : 𝒆 ≤ d) (hd' : d ≤ 𝑨) (hu : d ≤ 1)
    (hj : √j ≤ 2*z^2) (hl : escaped ψ N 𝒆 𝒉 ≤ allowance C H*𝑆) :
    Meadow.chargeAt ψ N j 𝒆 d 𝒉 𝒓 ≤ 10^64*b*𝑆 := by
  have hx := p.pos
  have hv := volume_pos L
  have hb := e.small
  have hf := annulus p e.deep e.pos e.cap hd e.wide hb e.inner e.lower e.endpt e.transfer hj
  have ht := toll_at p e.deep e.major hb e.toll e.radial hd'
  have hr := above p e.pos hb e.inner (basic p.toZone e)
  have he := Crest.width_pos p.toZone e.pos
  have hs := above p e.pos hb e.inner (pow_le_pow_left₀ he.le hd 2)
  have hd₀ := above p e.pos hb e.inner ((pow_le_of_le_one he.le (hd.trans hu)
    (by decide : 2 ≠ 0)).trans hd)
  rw [Meadow.chargeAt,Seam.omitted,Opposite.residualCost,Bridge.shellCost]
  linarith only [hf,ht,hr,hs,hd₀,(leak p e hl).2,show 0 ≤ b*𝑆 by positivity]

theorem center (p : Low ψ N C x z) (e : Sizes C H M R B δ b z)
    (hd : 𝒆 ≤ d) (hd' : d ≤ 𝑨) (hu : d ≤ 1)
    (hj : √j ≤ 2*z^2)
    (hl : ∀ o, escaped (Canopy.look o ψ) N 𝒆 𝒉 ≤ allowance C H*𝑆) :
    Meadow.rate ψ N j 𝒆 d 𝑨 𝒉 𝒓 (B*𝒘) ≤ 10^65*b*𝑆 := by
  have hx := p.pos
  have hv := volume_pos L
  have hb := e.small
  have hj' : (j:ℝ)+1 ≤ 5*z^4 := by
    have he := pow_le_pow_left₀ (sqrt_nonneg _) hj 2
    rw [sq_sqrt (Nat.cast_nonneg _)] at he
    linarith only [he,one_le_pow₀ (n:=4) p.one]
  have hf := cross p e hj' (hl false)
  have h₁ := axis (p.spin true) e hd hd' hu hj (hl true)
  have h₂ := axis (p.spin false) e hd hd' hu hj (hl false)
  have hr := above p e.pos hb e.inner (basic p.toZone e)
  rw [Meadow.rate,Meadow.centerCost,Fintype.sum_bool]
  linarith only [hf,h₁,h₂,hr,below p e,show 0 ≤ b*𝑆 by positivity]

end LakeTip
end Moat
