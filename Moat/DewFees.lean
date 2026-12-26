module

public import Moat.DewPieces

/-! # Separate local occupation from volume in each of the pair costs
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

theorem scalar (sc : Range L N j h r d w v α μ) (hd : d ≤ τ) (ψ : Wave (Site L)) :
    Ladder.fee L τ (h*(Ladder.count ψ h τ)) (Ladder.count ψ h τ) 𝒕 ≤ h*amount ψ j h r d w μ τ := by
  have hr := sc.toScale.rpos
  have hp := sc.toScale.dpos
  have hv := volume_pos L
  have hl := sc.pos
  have ht := sc.toScale.lowest hd
  have hτ := hp.trans_le hd
  have hu := sc.mu
  have hw : 0 ≤ ((√j+1)*√w*√(√τ)+μ*Spoke.angular d τ+√r*√τ)*𝑉 := by
    unfold Spoke.angular
    positivity
  rw [Ladder.fee,sqrt_mul hτ.le,amount,Wheel.load]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add
    (le_add_of_nonneg_left hw) (div_le_div_of_nonneg_left
      (sq_nonneg (Ladder.count ψ h τ)) (by positivity) ht)) hl.le)
  exact le_of_eq (by ring)

omit [NeZero L] in
theorem multiply (hh : 0 < h) (hg : 0 ≤ G) (hk : K*√N ≤ G*(√τ*√𝒕*√𝑉))
    (hA : 0 ≤ A) (hB : √τ*√𝒕*√𝑉*A ≤ B) :
    K*(h*√N*A) ≤ G*h*B := by
  linarith only [mul_le_mul_of_nonneg_right hk (mul_nonneg hh.le hA),
    mul_le_mul_of_nonneg_left hB (mul_nonneg hg hh.le)]

theorem vector (sc : Range L N j h r d w v α μ) (hd : d ≤ τ)
    (hg : 0 ≤ G) (hk : K*√N ≤ G*(√τ*√𝒕*√𝑉)) (ψ : Wave (Site L)) :
    K*Ladder.fee L r (h*√N) (Ladder.count ψ h τ) 𝒕 ≤ G*h*amount ψ j h r d w μ τ := by
  have hr := sc.toScale.rpos
  have hp := sc.toScale.dpos
  have hv := volume_pos L
  have ht := sc.pos.trans_le (sc.low.trans (sc.toScale.lowest hd))
  have hc := Ladder.count_pos ψ h τ
  have hu := sc.mu
  rw [Ladder.fee]
  refine multiply sc.pos hg hk (by positivity) ?_
  rw [sqrt_mul hr.le,mul_add,amount,Wheel.load,
    show √τ*√𝒕*√𝑉*(√r*√𝑉/√𝒕)=√r*𝑉*√τ by field_simp;rw [sq_sqrt hv.le]]
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  apply add_le_add
  · rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by
      unfold Spoke.angular
      positivity)) hv.le
  exact le_of_eq (by field_simp;rw [sq_sqrt ht.le];ring)

theorem global (sc : Range L N j h r d w v α μ) (hd : d ≤ τ)
    (hg : 0 ≤ G) (hk : K*√N ≤ G*(√τ*√𝒕*√𝑉)) (ψ : Wave (Site L)) :
    K*Spoke.budget ψ N j h r d τ ≤ G*h*amount ψ j h r d w μ τ := by
  have hr := sc.toScale.rpos
  have hp := sc.toScale.dpos
  have ht := hp.trans_le hd
  have hv := volume_pos L
  have hx : 0 ≤ (Ladder.count ψ h τ)^2/(r*d) := by positivity
  have hc := Ladder.count_pos ψ h τ
  rw [Spoke.budget,←Ladder.count]
  refine multiply sc.pos hg hk (by unfold Spoke.rate Spoke.angular;positivity) ?_
  rw [Spoke.rate,amount]
  linarith only [angle sc hd,vol sc hd,local_piece sc hd ψ,hx,show 0 ≤ √r*√τ*𝑉 by positivity]

end Dew
end Moat
