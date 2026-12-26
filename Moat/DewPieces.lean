module

public import Moat.Dew

/-! # Volume, angle and local occupation contributions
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

theorem vol (sc : Range L N j h r d w v α μ) (hd : d ≤ τ) :
    √τ*√𝒕*√𝑉*((√j+1)*√(𝑉/τ)) ≤ (√j+1)*√w*√(√τ)*𝑉 := by
  have hτ := sc.toScale.dpos.trans_le hd
  have hv := volume_pos L
  have ht : √𝒕 ≤ √w*√(√τ) := by
    rw [←sqrt_mul sc.wpos.le]
    exact sqrt_le_sqrt (min_le_right ..)
  rw [sqrt_div hv.le,show √τ*√𝒕*√𝑉*((√j+1)*(√𝑉/√τ)) =
      (√j+1)*√𝒕*𝑉 by field_simp;rw [sq_sqrt hv.le]]
  linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ (√j+1)*𝑉 by positivity)]

theorem angle (sc : Range L N j h r d w v α μ) (hd : d ≤ τ) :
    √τ*√𝒕*√𝑉*((√j+1)*(Spoke.angular d τ/(r*τ)*√N)) ≤ μ*Spoke.angular d τ*𝑉 := by
  have hτ := sc.toScale.dpos.trans_le hd
  have hv := volume_pos L
  have hr := sc.toScale.rpos
  have ht : √𝒕 ≤ √r*√τ := by
    rw [←sqrt_mul hr.le]
    exact sqrt_le_sqrt (min_le_left ..)
  have ha : 0 ≤ Spoke.angular d τ := by unfold Spoke.angular;positivity
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (sqrt_nonneg _))
      (sqrt_nonneg _)) (by positivity)).trans ?_
  rw [mul_left_comm (√j+1)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sc.step (by positivity :
    0 ≤ Spoke.angular d τ/(r*τ))) (by positivity)).trans_eq ?_
  field_simp
  rw [sq_sqrt hr.le,sq_sqrt hτ.le,sq_sqrt hv.le]
  ring

theorem local_piece (sc : Range L N j h r d w v α μ) (hd : d ≤ τ) (ψ : Wave (Site L)) :
    √τ*√𝒕*√𝑉*((Ladder.count ψ h τ)/(r*τ)) ≤ √𝑉*Wheel.load ψ h r w τ := by
  have ht := sc.pos.trans_le (sc.low.trans (sc.toScale.lowest hd))
  have hc := Ladder.count_pos ψ h τ
  have hv := volume_pos L
  have ht' : 𝒕 ≤ r*τ := min_le_left ..
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hc ht ht')
    (mul_nonneg (mul_nonneg (sqrt_nonneg τ) (sqrt_nonneg 𝒕)) (sqrt_nonneg 𝑉))).trans_eq ?_
  rw [Wheel.load]
  field_simp
  rw [sq_sqrt ht.le]
  ring

end Dew
end Moat
