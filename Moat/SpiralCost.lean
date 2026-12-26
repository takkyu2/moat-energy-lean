module

public import Moat.SpiralParams

/-! # Energy terms for the central band and the wider angular windows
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


structure Fit (L N j : ℕ) (d w : ℝ) : Prop extends Widths d w where
  density : (N:ℝ) = d^2*w*volume L
  length : ((j:ℝ)+1)*w ≤ d^2

variable (e : Fit L N j d w)

omit [NeZero L] in
theorem Fit.root (e : Fit L N j d w) : √N = d*√w*√(volume L) := by
  rw [e.density,sqrt_mul (mul_nonneg (sq_nonneg _) e.low.le),sqrt_mul (sq_nonneg _),
    sqrt_sq e.pos.le]

theorem root_start (e : Widths d w) : √(start d w) = √d*√w/10^160 := by
  rw [start,sqrt_div (mul_pos e.pos e.low).le,sqrt_mul e.pos.le,
    show (10:ℝ)^320=(10^160)^2 by ring,sqrt_sq (by positivity)]

theorem root_delta (e : Widths d w) : √(slope d) = √d/8 := by
  rw [slope,sqrt_div e.pos.le,show √64=(8:ℝ) by rw [sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num]

omit [NeZero L] in
theorem Fit.steps (e : Fit L N j d w) : √j*√w ≤ d := by
  rw [←sqrt_mul (Nat.cast_nonneg _)]
  exact (sqrt_le_sqrt (show (j:ℝ)*w ≤ d^2 by linarith only [e.low,e.length])).trans_eq
    (sqrt_sq e.pos.le)

variable (he : kinetic ψ ≤ height d w ^ 2*N)
include e he

theorem energy : √(kinetic ψ) ≤ height d w*√N := by
  refine (sqrt_le_sqrt he).trans_eq ?_
  rw [sqrt_mul (sq_nonneg _),sqrt_sq e.toWidths.height_pos.le]

theorem tail : kinetic ψ/(start d w)^2 ≤ N/10^260 := by
  have hd := e.pos
  have hw := e.low
  refine (div_le_div_of_nonneg_right he (sq_nonneg _)).trans_eq ?_
  unfold start height
  field_simp

theorem cost_le (ht : w ≤ t) : cost ψ t ≤ N/10^450 := by
  have hv := volume_pos L
  have hd := e.pos
  have hw := e.low
  apply le_of_sq_le_sq _ (by positivity)
  rw [cost,sq_sqrt (div_nonneg (mul_nonneg hv.le (kinetic_nonneg ψ)) (hw.trans_le ht).le)]
  refine (div_le_div_of_nonneg_left (mul_nonneg hv.le (kinetic_nonneg ψ)) hw ht).trans ?_
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he hv.le) hw.le).trans_eq ?_
  rw [height,e.density]
  field_simp

theorem shell_le : √d*cost ψ (start d w) ≤ N/10^290 := by
  have hv := volume_pos L
  have hd := e.pos
  have hw := e.low
  have hs := e.toWidths.start_pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt hd.le,cost,
    sq_sqrt (div_nonneg (mul_nonneg hv.le (kinetic_nonneg ψ)) hs.le)]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he hv.le) hs.le) hd.le).trans_eq ?_
  rw [height,start,e.density]
  field_simp

theorem toll_le : toll ψ N d (start d w) ≤ N/10^129 := by
  have hd := e.pos
  have hw := e.low
  have h₁ : √(kinetic ψ*N)/start d w ≤ N/10^130 := by
    rw [sqrt_mul (kinetic_nonneg _)]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (energy e he) (sqrt_nonneg _)) e.toWidths.start_pos.le).trans_eq ?_
    rw [mul_assoc,mul_self_sqrt (Nat.cast_nonneg _),height,start]
    field_simp
  rw [toll]
  linarith only [shell_le e he,h₁,Nat.cast_nonneg (α:=ℝ) N]

end Spiral
end Moat
