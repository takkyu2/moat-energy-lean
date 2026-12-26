module

public import Moat.SpiralCost

/-! # Arc costs at the endpoint of the angular cover
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Spiral
set_option exponentiation.threshold 3000
open Moat.Dual Moat.Spectral Moat.Aperture Moat.Side Moat.Seam Moat.Across
open Moat.Opposite Moat.Screen

variable {L N j n : ℕ} [NeZero L] {ψ : Wave (Site L)} {x y d w t : ℝ}

variable (e : Fit L N j d w) (he : kinetic ψ ≤ height d w ^ 2*N)
include e

theorem face_plate :
    √(start d w)*((start d w/(slope d)^2)*√(volume L)+√(slope d)*√N/(slope d)^2)
      ≤ 1000*√N/10^160 := by
  have hd := e.pos
  have hw := e.low
  have hv := volume_pos L
  have hr := e.toWidths.root
  have hs : √d ≤ 1 := (sqrt_le_sqrt e.toWidths.one).trans_eq sqrt_one
  rw [e.root,root_start e.toWidths,root_delta e.toWidths,slope,start]
  field_simp
  ring_nf
  rw [sq_sqrt hd.le]
  linarith only [mul_le_mul_of_nonneg_right hr hd.le,
    mul_le_mul_of_nonneg_right hs hw.le,e.span,sq_nonneg d]

theorem face_slopes :
    (12/slope d)*√(volume L) +
      (4*√(slope d)/√(start d w)+600000000*(j+1:ℝ)/slope d)*(√N/(slope d)^2)
        ≤ 10^165*√(volume L)/√w := by
  have hd := e.pos
  have hw := e.low
  have hv := volume_pos L
  rw [e.root,root_start e.toWidths,root_delta e.toWidths,slope]
  field_simp
  ring_nf
  rw [sq_sqrt hw.le]
  linarith only [mul_le_mul_of_nonneg_right e.toWidths.root hd.le,
    e.length,sq_nonneg d]

include he

theorem face_le : faceCost ψ N j (slope d) (start d w) ≤ N/10^138 := by
  have hd := e.pos
  have hw := e.low
  have hv := volume_pos L
  have hm := mul_le_mul_of_nonneg_right (face_plate e) (sqrt_nonneg (N:ℝ))
  have hb := mul_le_mul (face_slopes e) (energy e he) (sqrt_nonneg _) (by positivity)
  have h₁ : 10^165*√(volume L)/√w * (height d w*√N) = N/10^285 := by
    rw [height,e.root,e.density]
    field_simp
    rw [sq_sqrt hv.le]
  rw [h₁] at hb
  rw [div_mul_eq_mul_div (1000*√N),mul_assoc (1000:ℝ),mul_self_sqrt (Nat.cast_nonneg _)] at hm
  rw [faceCost]
  linarith only [hm,hb,Nat.cast_nonneg (α:=ℝ) N]

theorem loss_le : Bridge.loss ψ N j (slope d) (start d w) ≤ N/10^134 := by
  have h₁ : slope d*start d w*volume L = N/(64*10^320) := by
    rw [e.density,slope,start];ring
  rw [Bridge.loss,arcCost,root_delta e.toWidths]
  linarith only [cost_le e he e.toWidths.delta,tail e he,face_le e he,shell_le e he,
    h₁,Nat.cast_nonneg (α:=ℝ) N]

theorem missed_le
    (hg : escaped ψ N (slope d) (start d w) ≤ Bridge.loss ψ N j (slope d) (start d w)) :
    missed ψ N (slope d) (start d w) ≤ N/10^66 := by
  rw [missed]
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,(mul_le_mul_of_nonneg_right (hg.trans (loss_le e he))
    (by positivity)).trans ?_⟩
  linarith only [sq_nonneg (N:ℝ)]

end Spiral
end Moat
