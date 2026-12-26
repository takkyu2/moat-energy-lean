module

public import Moat.RulerFinite

/-! # Absorbing order-four and order-eight losses in a fixed additive constant
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Ruler
variable {L N : ℕ} {a x y : ℝ}
local notation "𝑰" => Contour.phaseI
local notation "𝒆" => (y^(-8:ℤ))
local notation "𝜀" => (32*𝒆+y^(-4:ℤ))
local notation "𝒏" => x^1600
local notation "𝒘" => (x^800/y)
local notation "𝑹" => (𝒏*volume L)
local notation "𝒦" => (𝑰/2+buffer a/y^2)
set_option exponentiation.threshold 6000
def margin (a : ℝ) := 10*𝑰 + 4 + 22*buffer a
def reserve (a : ℝ) := 2*(margin a+4*𝑰)
def divisor (a y : ℝ) := 𝑰 + reserve a/y^2
def aim (a x y : ℝ) := (x^1600)^2*(x^800/y)/divisor a y

theorem margin_pos (ha : 0 ≤ a) : 0 < margin a := by
  have := Contour.phaseI_pos
  have := buffer_pos ha
  unfold margin
  positivity

theorem reserve_pos (ha : 0 ≤ a) : 0 < reserve a := by
  have := Contour.phaseI_pos
  have := margin_pos ha
  unfold reserve
  positivity

theorem divisor_ge (ha : 0 ≤ a) (y : ℝ) : 𝑰 ≤ divisor a y :=
  le_add_of_nonneg_right (div_nonneg (reserve_pos ha).le (sq_nonneg _))

theorem divisor_pos (ha : 0 ≤ a) (y : ℝ) : 0 < divisor a y :=
  Contour.phaseI_pos.trans_le (divisor_ge ha _)

namespace Base
variable (s : Base L x y)
include s

theorem correction : Range s 𝜀 0 0 (-4) (-3) :=
  (((s.C 32).mul s.tolerance).add (s.power (-4))).adapt

theorem half_remains : 1/2 ≤ 1-2*𝜀 := by
  have he := s.correction.le (s.unit.div (s.C 4))
  linarith only [he]

theorem inflation (ha : 0 ≤ a) :
    4*(𝒦*((1+10*𝒆)/2)+𝒆) ≤ 𝑰+margin a/y^2 := by
  have hp := buffer_pos ha
  have hu := (s.tolerance.mul (s.log_base.pow 2)).le s.unit
  have hc := mul_le_mul_of_nonneg_left hu Contour.phaseI_pos.le
  have he := mul_le_mul_of_nonneg_left s.eps_le hp.le
  apply le_of_mul_le_mul_right _ (pow_pos s.pos 2)
  unfold margin
  rw [mul_assoc (4:ℝ),add_mul, mul_right_comm 𝒦, add_mul (𝑰/2),
    div_mul_cancel₀ _ (pow_ne_zero _ s.pos.ne'),add_mul 𝑰,
    div_mul_cancel₀ _ (pow_ne_zero _ s.pos.ne')]
  linarith only [hc,he,hu]

theorem compensation (ha : 0 ≤ a) :
    𝑰+margin a/y^2 ≤ divisor a y * (1-2*𝜀)^2 := by
  have hi := Contour.phaseI_pos
  have hp := reserve_pos ha
  have he := (s.correction.mul (s.log_base.pow 2)).le s.unit
  have ht := s.correction.le (s.unit.div (s.C 8))
  have hu : 1/2 ≤ (1-2*𝜀)^2 := by linarith only [ht,sq_nonneg 𝜀]
  have hh := mul_le_mul_of_nonneg_left hu hp.le
  have hc := mul_le_mul_of_nonneg_left he hi.le
  have hd := mul_nonneg (mul_nonneg hi.le (sq_nonneg y)) (sq_nonneg 𝜀)
  apply le_of_mul_le_mul_right _ (pow_pos s.pos 2)
  unfold divisor
  rw [add_mul 𝑰, div_mul_cancel₀ _ (pow_ne_zero _ s.pos.ne'),
    mul_right_comm (𝑰+_),add_mul 𝑰,div_mul_cancel₀ _ (pow_ne_zero _ s.pos.ne')]
  unfold reserve at hh ⊢
  linarith only [hh,hc,hd]

end Base

end Ruler
end Moat
