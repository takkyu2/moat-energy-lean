module

public import Moat.SpiralAnnulus

/-! # Full error after exclusion of a neighborhood of zero total momentum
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
include he

theorem omitted_le
    (hg : escaped ψ N (slope d) (start d w) ≤ Bridge.loss ψ N j (slope d) (start d w)) :
    omitted ψ N j (slope d) d (start d w) (d^2) ≤ N/10^63 := by
  rw [omitted,residualCost]
  linarith only [missed_le e he hg,annulus_le e he,toll_le e he,
    cost_le e he (e.span.trans e.toWidths.sq),cost_le e he e.span,
    Nat.cast_nonneg (α:=ℝ) N]

theorem fee_le
    (hg : escaped ψ N (slope d) (start d w) ≤ Bridge.loss ψ N j (slope d) (start d w)) :
    Bridge.fee ψ N j (slope d) d (start d w) w (d^2) (Wheel.margin (d^2) w) Wheel.coupling ≤
      N/100 := by
  have hs : Bridge.shellCost ψ N (slope d) d (start d w) w ≤ N/10^64 := by
    rw [Bridge.shellCost]
    linarith only [missed_le e he hg,toll_le e he,cost_le e he le_rfl,
      Nat.cast_nonneg (α:=ℝ) N]
  have hv : √(6*N*(kinetic ψ/(start d w)^2)) ≤ N/10^129 := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,(mul_le_mul_of_nonneg_left (tail e he) (by positivity)).trans ?_⟩
    linarith only [sq_nonneg (N:ℝ)]
  have ht := (mul_le_mul_of_nonneg_left hs
    (mul_pos (by norm_num) (testNorm_pos ..)).le).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Wheel.norm_le (pow_pos e.pos 2) e.low)
        (by norm_num : (0:ℝ) ≤ 4)) (by positivity))
  rw [Bridge.fee,show 44*Wheel.margin (d^2) w*volume L=44*N/10^12 by rw [Wheel.margin,e.density];ring]
  refine (add_le_add
    (add_le_add (add_le_add (add_le_add ht le_rfl) le_rfl)
      (mul_le_mul_of_nonneg_left (omitted_le e he hg) (by norm_num)))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by norm_num))
      (sq_nonneg _))).trans ?_
  rw [Wheel.coupling]
  ring_nf
  linarith only [Nat.cast_nonneg (α:=ℝ) N]

end Spiral
end Moat
