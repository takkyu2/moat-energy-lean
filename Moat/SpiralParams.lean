module

public import Moat.WheelSum

/-! # The tip and remote cutoffs with different widths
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


def slope (d : ℝ) := d/64
def start (d w : ℝ) := d*w/10^320
def height (d w : ℝ) := d*w/10^450

structure Widths (d w : ℝ) : Prop where
  pos : 0 < d
  low : 0 < w
  tiny : d ≤ 1/10^500
  span : w ≤ d^2
  lower : 10^450*d^3 ≤ w
  compat : d^5 ≤ w^2

theorem Widths.one (e : Widths d w) : d ≤ 1 := e.tiny.trans (by norm_num)
theorem Widths.sq (e : Widths d w) : d^2 ≤ d := pow_le_of_le_one e.pos.le e.one (by decide)
theorem Widths.root (e : Widths d w) : √w ≤ d :=
  (sqrt_le_sqrt e.span).trans_eq (sqrt_sq e.pos.le)
theorem Widths.start_pos (e : Widths d w) : 0 < Spiral.start d w :=
  div_pos (mul_pos e.pos e.low) (by norm_num)
theorem Widths.height_pos (e : Widths d w) : 0 < Spiral.height d w :=
  div_pos (mul_pos e.pos e.low) (by norm_num)

theorem Widths.narrow (e : Widths d w) : 100000000*start d w ≤ (slope d)^2 := by
  unfold Spiral.start slope
  linarith only [mul_le_mul_of_nonneg_left (e.span.trans e.sq) e.pos.le,sq_nonneg d]

theorem Widths.grid (e : Widths d w) : d^2*w ≤ height d w := by
  unfold Spiral.height
  linarith only [mul_le_mul_of_nonneg_left e.tiny (mul_pos e.pos e.low).le,
    mul_pos e.pos e.low]

theorem Widths.le (e : Widths d w) : height d w ≤ start d w := by
  unfold Spiral.height Spiral.start
  linarith only [mul_pos e.pos e.low]

theorem Widths.grow (e : Widths d w) : start d w ≤ w := by
  unfold Spiral.start
  linarith only [mul_le_mul_of_nonneg_right e.one e.low.le,e.low]

theorem Widths.delta (e : Widths d w) : w ≤ slope d := by
  unfold slope
  linarith only [e.pos,e.span,mul_le_mul_of_nonneg_left e.tiny e.pos.le]

theorem Widths.bound (e : Widths d w) : start d w ≤ d*d^2 := by
  unfold Spiral.start
  linarith only [mul_le_mul_of_nonneg_left e.span e.pos.le,mul_pos e.pos e.low]

theorem parameters (e : Widths d w) (hn : (N:ℝ) = d^2*w*volume L)
    (hl : 1 ≤ (d^2*w)*L) (hj : 3 ≤ 4^n*start d w) :
    Bridge.Parameters L N n (slope d) d (start d w) w (d^2)
      (Wheel.margin (d^2) w) Wheel.coupling := by
  have hd := e.pos
  have hw := e.low
  have hv := volume_pos L
  have hs := e.grid.trans e.le
  refine ⟨⟨by unfold slope; positivity,?_,e.tiny.trans (by norm_num),e.start_pos,?_,?_,?_,?_⟩,
    ?_,e.bound,e.grow,e.span,e.sq,?_,hj,?_,by unfold Wheel.coupling;norm_num,?_⟩
  · unfold slope; linarith only [hd]
  · linarith only [e.start_pos,e.narrow]
  · exact hl.trans (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _))
  · rw [hn,start]
    linarith only [show 0 < d^2*w*volume L by positivity]
  · rw [hn]
    exact mul_le_mul_of_nonneg_right (hs.trans (e.grow.trans e.span)) hv.le
  · rw [start]
    linarith only [mul_le_mul_of_nonneg_right e.lower hd.le,show 0 ≤ d*w by positivity]
  · rw [hn]
    exact mul_le_mul_of_nonneg_right (hs.trans e.grow) hv.le
  · rw [Wheel.margin,start]
    linarith only [show 0 ≤ d^2*w by positivity]
  · unfold Wheel.coupling; norm_num

omit [NeZero L] in
theorem balance (e : Widths d w) (hn : (N:ℝ) = d^2*w*volume L)
    (hl : 1 ≤ (d^2*w)*L) (hj : 3 ≤ 4^j*height d w) (hs : ((j:ℝ)+1)*w ≤ d^2) :
    Wheel.Balance L N j (height d w) (d^2) d w := by
  refine ⟨⟨e.height_pos,hl.trans (mul_le_mul_of_nonneg_right e.grid (Nat.cast_nonneg _)),
    hj,e.le.trans (e.bound.trans_eq (mul_comm ..)),?_,le_rfl,e.low,e.span,?_⟩,hn,?_⟩
  · linarith only [e.pos,mul_le_mul_of_nonneg_right e.tiny e.pos.le]
  · exact le_trans (le_of_eq (by ring)) e.compat
  · linarith only [e.low,hs]

end Spiral
end Moat
