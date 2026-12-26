module

public import Moat.RulerTails

/-! # A bounded additive error in the squared logarithmic scale
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Ruler
open Moat.Quill Moat.Chords Moat.Spectral Moat.Cloud Moat.Pane Moat.Aperture
variable {L N : ℕ} {x y θ p : ℝ}
local notation "𝒛" => sizes L x y θ p
local notation "𝒔" => (x^800*y^(1000000000:ℤ))
local notation "𝒗" => (p+16*𝒔)
local notation "𝑽" => volume L
local notation "𝒁" => pieces L 𝒔
local notation "𝒆" => (y^(-8:ℤ))
local notation "𝒘" => (x^800/y)
local notation "𝛂" => (y^(-100000:ℤ))
local notation "𝒅" => (x^400*y^(-1000:ℤ))
local notation "𝛔" => (x^800*y^(-2000000000:ℤ))
local notation "𝒖" => (x^800*y^(-2500000000:ℤ))
local notation "𝒃" => (y^(10000000:ℤ))
local notation "𝒕" => (x^1200*y^(400:ℤ))
local notation "𝜈" => (2*x^800)
local notation "𝒎" => (2*x^1200)
local notation "𝒏" => x^1600
set_option exponentiation.threshold 6000

local notation "𝑱" => ⌈y^4⌉₊
local notation "𝒂" => (𝒃*𝒘/4)
local notation "𝝉" => (16*𝒖)
local notation "𝑨" => (x^400*y^(200:ℤ))
local notation "𝑹" => (𝒏*𝑽)
set_option maxHeartbeats 600000
local notation "𝒓" => (1+𝒆)
local notation "𝒄" => (𝒏*y^(-20:ℤ))
local notation "𝒂₀" => (𝒏*y^(-32:ℤ))
local notation "𝒃₁" => (y^(-100:ℤ))
local notation "𝜷" => (y^(20:ℤ))
local notation "𝜷₀" => (y^(24:ℤ))
local notation "𝑩" => (y^(100:ℤ))
local notation "𝒘₁" => (x^800*y^(-3000:ℤ))
local notation "𝑫" => (y^(-10000:ℤ)/x^400)
local notation "𝑮" => (y^(200:ℤ))
local notation "𝑲" => (y^(10:ℤ))
local notation "𝑰" => Fin 9
local notation "𝑭" => Mirror.fee 𝑰 𝒓
local notation "𝒕₁" => (y^(-300000:ℤ))
local notation "𝛅" => (x^1601+x^4000/𝒕^2)
local notation "𝒇" => (64/(𝒖*L))
local notation "𝒉" => (y^(-50000000000:ℤ))
local notation "𝒃₀" => (𝒘*y^(10:ℤ))
variable {a : ℝ}
local notation "𝛈" => (y^(-50000000:ℤ))
local notation "𝑰₁" => Contour.phaseI
local notation "𝑳" => (Mica.leading 𝛈/𝒘)
local notation "𝒀" => (𝒓^3*(Mica.price a 𝒘 𝛈*𝒘))
local notation "𝑯" => (2*𝛂)
local notation "𝑾" => (2*(𝒃*𝒘))
local notation "𝑷" => ((3*𝒆)^2)
local notation "𝑭₂" => Furrow.direct L N 𝒛 𝒓 𝑷 𝑳
local notation "𝑵" => Vane.normLow 𝑯 𝒘
local notation "𝑴" => Vane.normHigh 8 𝑯 𝒘 𝑾
local notation "𝚻" => Quill.tails a 𝒓 𝒉 𝒏 (Quill.directCost 𝒛)
    (Quill.returnCost 𝒛 𝒓) (𝑭/2)
local notation "𝒆₁" => Quill.extra a 𝒓 𝒉 (Quill.returnCost 𝒛 𝒓)
local notation "𝒇₁" => ((102*𝒇*L)^2)
def addition (a : ℝ) := (1+3*π*a)*𝑰₁+2*Mica.extra
def buffer (a : ℝ) := 1+512*(𝑰₁+addition a)

theorem extra_positive : 0 < Mica.extra := by unfold Mica.extra;positivity

theorem addition_pos (ha : 0 ≤ a) : 0 < addition a := by
  have := Contour.phaseI_pos
  have := extra_positive
  unfold addition
  positivity

theorem buffer_pos (ha : 0 ≤ a) : 0 < buffer a := by
  have := Contour.phaseI_pos
  have := addition_pos ha
  unfold buffer
  positivity

theorem expand {e : ℝ} (he : 0 ≤ e) (hu : e ≤ 1) (m : ℕ) :
    (1+e)^m ≤ 1+(2^m-1)*e := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ,pow_succ]
    refine (mul_le_mul_of_nonneg_right ih (by positivity)).trans ?_
    have hh := mul_nonneg (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (n:=k)
      (show (1:ℝ) ≤ 2 by norm_num))) he) (sub_nonneg.mpr hu)
    linarith only [hh]

local notation "𝑲₀" => (𝑰₁/2+buffer a/y^2)
local notation "𝒦" => (𝑲₀/𝒘)

namespace Base
variable (s : Base L x y)
include s

theorem leading_bound : Mica.leading 𝛈 ≤ 𝒓^2*(𝑰₁/2) := by
  have ht := s.tolerance_integral.le s.tolerance
  have he : 1/2+𝛈 ≤ 𝒓^2/2 := by linarith only [ht,sq_nonneg 𝒆]
  unfold Mica.leading
  exact (mul_le_mul_of_nonneg_right he Contour.phaseI_pos.le).trans_eq (by ring)

theorem inflated (ha : 0 ≤ a) :
    𝒓^9*(y^2/2*𝑰₁+addition a)+1 ≤ 𝑲₀*y^2 := by
  have hi := Contour.phaseI_pos
  have hp := addition_pos ha
  have hu := expand s.eps.le s.eps_le 9
  have he : 𝒆*y^2 ≤ 1 := (s.tolerance.mul (s.log_base.pow 2)).le s.unit
  have ht : 𝒓^9*y^2 ≤ y^2+511 := by
    have hh := mul_le_mul_of_nonneg_right hu (sq_nonneg y)
    linarith only [hh,he]
  have hq := mul_le_mul_of_nonneg_right ht hi.le
  have hc := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.dilation.pos.le s.stretch_le 9) hp.le
  rw [add_mul (𝑰₁/2),div_mul_cancel₀ _ (pow_ne_zero _ s.pos.ne')]
  unfold buffer
  linarith only [hq,hc,hi]

theorem bare (ha : 0 ≤ a) : 𝒓^9*(𝑰₁/2) ≤ 𝑲₀ := by
  apply le_of_mul_le_mul_right _ (pow_pos s.pos 2)
  have hb := mul_pos (pow_pos s.dilation.pos 9) (addition_pos ha)
  linarith only [s.inflated ha,hb]

theorem price_pos (ha : 0 ≤ a) : 0 < 𝒦 := by
  have := Contour.phaseI_pos
  have := buffer_pos ha
  have := s.width.pos
  have := s.pos
  positivity

end Base

end Ruler
end Moat
