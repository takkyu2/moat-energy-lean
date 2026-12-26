module

public import Moat.SpiralFace

/-! # The omitted annulus at scale d squared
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

omit [NeZero L] in
theorem first : w*√(volume L) ≤ √N := by
  rw [e.root]
  refine mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)
  exact (mul_self_sqrt e.low.le).symm.le.trans
    (mul_le_mul_of_nonneg_right e.toWidths.root (sqrt_nonneg _))

omit [NeZero L] in
theorem middle : √j*w*√(volume L) ≤ √N := by
  rw [e.root]
  refine mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)
  exact (show √j*w = √j*√w*√w by rw [mul_assoc,mul_self_sqrt e.low.le]).le.trans
    (mul_le_mul_of_nonneg_right e.steps (sqrt_nonneg _))

theorem root_volume : √(N/d) = 10^160*√(start d w)*√(volume L) := by
  have hd := e.pos
  have hw := e.low
  have hv := volume_pos L
  rw [e.density,show d^2*w*volume L/d = d*w*volume L by field_simp,
    sqrt_mul (by positivity),sqrt_mul hd.le,root_start e.toWidths]
  ring

include he

theorem annulus_le :
    annulusCost ψ N j d (start d w)/√(d^2) ≤ N/10^109 := by
  have hd := e.pos
  have hw := e.low
  have hv := volume_pos L
  have hs := e.toWidths.start_pos
  have hp := sqrt_nonneg (N:ℝ)
  have hm := mul_le_mul_of_nonneg_right (middle e) hp
  have hf := mul_le_mul_of_nonneg_right (first e) hp
  rw [mul_self_sqrt (Nat.cast_nonneg _)] at hm hf
  rw [annulusCost,seriesCost,root_volume e,sqrt_sq hd.le]
  refine (div_le_div_of_nonneg_right
    (add_le_add
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (energy e he) (sqrt_nonneg _)) (by positivity)))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (energy e he) (by positivity))
        (by positivity))) hd.le).trans ?_
  rw [show 10^50*(10^160*√(start d w)*√(volume L))*√(start d w) =
      10^210*start d w*√(volume L) by
      ring_nf; rw [sq_sqrt hs.le]; ring]
  field_simp
  rw [height,start]
  linarith only [mul_le_mul_of_nonneg_left hm hd.le,mul_le_mul_of_nonneg_left hf hd.le,
    mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) N)]

end Spiral
end Moat
