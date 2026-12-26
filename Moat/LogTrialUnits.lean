module

public import Moat.LogTrialBox

/-! # Scalar units for the mass, residual and first kinetic moment
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace LogTrial

open Moat.Duet Moat.Contour
variable {B R N : ℕ}
    {Z C P L t w n a b d g y x v : ℝ}

open Mosaic.Ramp

def unit (t w : ℝ) := t^2*√w
def amount (N : ℕ) (t w : ℝ) := (N:ℝ)^4*unit t w/w
def minor (C : ℝ) (N : ℕ) (t w : ℝ) := √(fee C/N)*unit t w
def major (C : ℝ) (N : ℕ) (t w : ℝ) := √(allowance (fee C) N)*unit t w

namespace Box
variable (s : Box b Z P C N w t R B)
include s

theorem unit_pos : 0 < unit t w := by
  have := s.positive
  have := s.amp
  unfold unit;positivity

theorem fee_one : 1 ≤ fee C := s.oneC.trans s.keep
theorem fee_pos : 0 < fee C := s.posC.trans_le s.keep
theorem fee_le : fee C ≤ N := by linarith only [s.fee_pos,s.many]

theorem errors : allowance (fee C) N ≤ 2*fee C := by
  rw [allowance]
  linarith only [s.main,s.keep,div_le_self s.fee_pos.le s.oneN]

theorem size_eq : (amount N t w)^2 = N^8*size t w := by
  have hw := s.positive
  unfold amount unit size
  rw [div_pow,mul_pow,mul_pow,sq_sqrt hw.le]
  field_simp

theorem price_eq : (unit t w)^2 = price t w := by
  rw [unit,mul_pow,sq_sqrt s.positive.le,price,←pow_mul]

theorem small_eq : (minor C N t w)^2 = fee C * price t w / N := by
  have hf := s.fee_pos
  rw [minor,mul_pow,s.price_eq,sq_sqrt (by positivity)]
  ring

theorem major_eq : (major C N t w)^2 = price t w * allowance (fee C) N := by
  have hf := s.fee_pos
  have hi := phaseI_pos
  have hp : 0 ≤ allowance (fee C) N := by unfold allowance;positivity
  rw [major,mul_pow,s.price_eq,sq_sqrt hp,mul_comm]

theorem unit_small : unit t w ≤ (N:ℝ)^2*w^2*√w := by
  rw [unit,←mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.amp.le s.amplitude 2) (by positivity)

theorem amount_pos : 0 < amount N t w := by
  have := s.positive
  have := s.npos
  have := s.unit_pos
  unfold amount;positivity

theorem minor_pos : 0 ≤ minor C N t w := mul_nonneg (sqrt_nonneg _) s.unit_pos.le
theorem major_pos : 0 ≤ major C N t w := mul_nonneg (sqrt_nonneg _) s.unit_pos.le

end Box

end LogTrial
end Moat
