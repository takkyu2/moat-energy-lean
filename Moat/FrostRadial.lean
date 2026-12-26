module

public import Moat.FrostFee
public import Moat.FrostRatios

/-! # Radial truncations before and after the exchange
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

theorem radial (hn : √N ≤ ν*√𝑉) (hh : 0 < h)
    (hc : count ψ h τ ≤ 4*√N) :
    Thicket.radial ψ h τ t ≤ 2560000*h*𝑇*D := by
  have hs := (div_le_iff₀ (sqrt_pos.mpr p.radial)).mpr p.slope
  have hd := count_pos ψ h τ
  have he := fee hn p.pos hh p.root zero_le_one
    (show h*count ψ h τ ≤ 4*h*√N by linarith only [mul_le_mul_of_nonneg_left hc hh.le])
    (by positivity) hc p.radial p.angle ((one_mul _).trans_le hs)
    ((one_mul _).trans_le p.count)
  rw [one_mul] at he
  unfold Thicket.radial
  linarith only [he]

theorem body (hn : √N ≤ ν*√𝑉) (hh : 0 < h)
    (hc : count ψ h τ ≤ 4*√N) :
    𝑃*Ladder.fee L r (h*√N) (count ψ h τ) (r*τ) ≤ 20*𝑭 := by
  have hr := p.scale
  have ht := p.angle
  have hd := p.root
  have hv := p.pos
  have hw := p.right
  have hu : 𝑃*(√r/√(r*τ)) ≤ 𝑄 := by
    refine le_trans ?_ p.low
    rw [sqrt_mul hr.le,←mul_div_assoc,div_le_iff₀ (by positivity)]
    exact le_of_eq (by ring)
  exact (fee hn hv hh (by positivity) (by positivity)
    (show h*√N ≤ 4*h*√N by linarith only [show 0 ≤ h*√N by positivity])
    (by positivity) hc (by positivity) hr hu p.weight).trans_eq (by ring)

end Frost
end Moat
