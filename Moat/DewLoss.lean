module

public import Moat.DewFees

/-! # The label-shift cost is subleading even before angular summation
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Dew
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral Moat.SpanPair
open Moat.Dual Moat.Localized Moat.Aperture Moat.Prism Moat.Record Moat.Fan
open Moat.Ladder Moat.Side
variable {L N j n : ℕ} [NeZero L] {k q z i l : Site L}
    {Z Y S R D : Finset (Site L)} {r d t h τ δ a b w u v A B C θ α s : ℝ}
    {f g m : Site L → ℝ} {F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {M : Family L Unit (Site L)} {T : Tag L}


open Moat.Thicket
variable {μ G ρ K H x y z₀ ξ β ε : ℝ}
    {I : Type} [Fintype I] [Nonempty I]
local notation "𝑉" => volume L
local notation "𝒕" => selected r w τ
local notation "𝒄" => Ladder.count ψ h τ

theorem rank (sc : Range L N j h r d w v α μ) :
    Relay.rankFee L r (r*(1/4)) N ≤ 2*(r*√𝑉) := by
  have hr := sc.toScale.rpos
  have hv := volume_pos L
  have he : √(r*r*𝑉) = r*√𝑉 := by rw [sqrt_mul (by positivity),sqrt_mul_self hr.le]
  rw [Relay.rankFee,two_mul,←he]
  exact add_le_add (sqrt_le_sqrt (by linarith only [show 0 ≤ r^2*𝑉 by positivity]))
    (sqrt_le_sqrt (sc.density.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left sc.span hr.le) hv.le)))

theorem shift (sc : Range L N j h r d w v α μ) (hd : d ≤ τ)
    (hg : 0 ≤ G) (hk : K*√N ≤ G*(√τ*√𝒕*√𝑉)) :
    K*Canopy.loss L N r (r*(1/4)) τ ≤ 300000*G*(r^2*√r)*𝑉 := by
  have hr := sc.toScale.rpos
  have hv := volume_pos L
  have ht := sc.toScale.dpos.trans_le hd
  have he : √τ*√𝒕 ≤ √r*τ := by
    refine (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (show 𝒕 ≤ r*τ from min_le_left ..))
      (sqrt_nonneg _)).trans_eq ?_
    rw [sqrt_mul hr.le,mul_left_comm, mul_self_sqrt ht.le]
  have hu := hk.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right he (sqrt_nonneg _)) hg)
  rw [Canopy.loss,show K*(1000*(150*r/τ)*Relay.rankFee L r (r*(1/4)) N*√N) =
    K*√N*Relay.rankFee L r (r*(1/4)) N*(1000*(150*r/τ)) by ring]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hu (rank sc)
    (by unfold Relay.rankFee;positivity) (by positivity)) (by positivity)).trans_eq ?_
  field_simp
  rw [sq_sqrt hv.le]
  ring

end Dew
end Moat
