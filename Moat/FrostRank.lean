module

public import Moat.FrostFee
public import Moat.FrostRatios

/-! # Rank fees for both short lists, including the label loss
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Frost
open Moat.Chords Moat.Spectral Moat.Ladder
variable {L N j n : ℕ} [NeZero L] {I : Type} [Fintype I] {S : Finset (Site L)}
    {ψ : Wave (Site L)} {o : Bool}
    {θ τ r w σ α ν t D ρ a b B h d G K δ u e R y h₀ : ℝ}
local notation "𝑉" => volume L
local notation "𝑃" => (√τ*√t)
local notation "𝑄" => ((w+ν)*D)
local notation "𝑇" => (ν*𝑉)
local notation "𝑭" => (h*𝑇*𝑄)
local notation "𝑹" => (r*√r*(r+ν))

variable (p : Widths r w σ τ t ν D)
include p

variable {s v X : ℝ}

omit p [NeZero L] in
theorem rank (hn : √N ≤ ν*√𝑉) (hr : 0 < r) (hs : 0 ≤ s) :
    Relay.rankFee L r s N ≤ (√(r*s)+ν)*√𝑉 := by
  rw [Relay.rankFee,sqrt_mul (mul_nonneg hr.le hs),add_mul]
  exact add_le_add le_rfl hn

theorem pay (hn : √N ≤ ν*√𝑉) (hh : 0 < h) (hs : 0 ≤ s) (hv : 0 < v) (hx : 0 ≤ X)
    (he : 𝑃*(√(r*s)/v+ν/v) ≤ X) :
    𝑃*(Relay.rankFee L r s N*(h*√N/v)) ≤ 4*h*𝑇*X := by
  have he' : 𝑃*(Relay.rankFee L r s N/v) ≤ X*√𝑉 := by
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (rank hn p.scale hs) hv.le) (by positivity : 0 ≤ 𝑃)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right he (sqrt_nonneg 𝑉))
    ring
  rw [show Relay.rankFee L r s N*(h*√N/v) = h*√N*(Relay.rankFee L r s N/v) by ring]
  exact product hn p.pos hh hx (by linarith only [show 0 ≤ h*√N by positivity])
    (by positivity) he'

theorem axial (hn : √N ≤ ν*√𝑉) (hh : 0 < h) :
    𝑃*(Relay.rankFee L r (3*(r*τ)) N*(h*√N/(r*τ))) ≤ 12*𝑭 := by
  have hr := p.scale
  have ht := p.angle
  have hv := p.pos
  have hw := p.right
  have hd := p.root
  exact (pay p hn hh (by positivity) (by positivity) (by positivity) p.rank).trans_eq (by ring)

theorem narrow (hn : √N ≤ ν*√𝑉) (hh : 0 < h) (hs : 0 < σ) :
    𝑃*(Relay.rankFee L r (3*σ) N*(h*√N/t)) ≤ 8*𝑭 := by
  have hr := p.scale
  have ht := p.radial
  have hv := p.pos
  have hw := p.right
  have hd := p.root
  have hu : √(r*(3*σ)) ≤ 2*w := by
    have hc := (sqrt_le_iff.mp p.thin).2
    exact sqrt_le_iff.mpr ⟨by positivity,by linarith only [hc,sq_nonneg w]⟩
  have he : 𝑃*(√(r*(3*σ))/t+ν/t) ≤ 2*𝑄 := by
    rw [←add_div]
    refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (show √(r*(3*σ))+ν ≤ 2*(w+ν) by linarith) ht.le) (by positivity : 0 ≤ 𝑃)) ?_
    have hz := p.shift
    simp only [div_eq_mul_inv] at hz ⊢
    linarith only [hz]
  exact (pay p hn hh (by positivity) ht (by positivity) he).trans_eq (by ring)

end Frost
end Moat
