module

public import Moat.RulerInflate

/-! # A single price for the zero and two creation terms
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
local notation "𝑲₀" => (𝑰₁/2+buffer a/y^2)
local notation "𝒦" => (𝑲₀/𝒘)
namespace Base
variable (s : Base L x y)
include s

theorem price_low (ha : 0 ≤ a) (hy : ample a y) :
    𝒓*((1+a*(𝒃*𝒘)^2)*𝑳) ≤ 𝒦 := by
  have hd := ((s.fixed hy.1).mul ((s.extent.mul s.width).pow 2)).le s.tolerance
  have hr := s.dilation.pos
  have hp := Contour.phaseI_pos
  have hw := s.width.pos
  have hb : 1+a*(𝒃*𝒘)^2 ≤ 𝒓 := add_le_add le_rfl hd
  have ht := (s.leading hy).pos
  have hi := pow_le_pow_right₀ s.stretch.le (by decide : 4 ≤ 9)
  calc
    _ ≤ 𝒓*(𝒓*(𝒓^2*(𝑰₁/2)/𝒘)) := by gcongr; exact s.leading_bound
    _ = 𝒓^4*(𝑰₁/2)/𝒘 := by ring
    _ ≤ 𝒓^9*(𝑰₁/2)/𝒘 := by gcongr
    _ ≤ _ := div_le_div_of_nonneg_right (s.bare ha) hw.le

theorem price_high (ha : 0 ≤ a) (hu : log (1/𝒘) ≤ y^2/2+1) :
    2*Mica.price a 𝒘 𝛈 ≤ 𝒓^2*(y^2/2*𝑰₁+addition a) := by
  have hp := Contour.phaseI_pos
  have hh := s.tolerance_integral.pos
  have hl : 0 < Mica.leading 𝛈 := by unfold Mica.leading;positivity
  have ht := mul_le_mul (add_le_add hu (le_refl (3*π*a))) s.leading_bound hl.le
    (by positivity)
  have hi := mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=2) s.stretch.le) extra_positive.le
  unfold addition Mica.price
  linarith only [ht,hi]

theorem density_id : 𝒏 = 𝒘^2*y^2 := by
  have hy := s.pos
  field_simp

theorem price_return (ha : 0 ≤ a) (hy : ample a y) (hl : -log x ≤ y^2)
    (hu : log (1/𝒘) ≤ y^2/2+1) :
    𝒓^2*(2*(((1+y^(-10:ℤ))*𝒓)*𝒀))+𝒆₁ ≤ 𝒦*𝒏 := by
  have hr := s.dilation.pos
  have hw := s.width.pos
  have hp := (s.leading hy).pos
  have hz := (s.width_log hl).pos
  have he := extra_positive
  have hd : 0 < Mica.price a 𝒘 𝛈 := by unfold Mica.price;positivity
  have ht : 1+y^(-10:ℤ) ≤ 𝒓 := add_le_add le_rfl (s.decay.le s.tolerance)
  have hx := s.extra (θ:=θ) (p:=p) hy hl
  calc
    _ ≤ 𝒓^2*(2*((𝒓*𝒓)*𝒀))+𝒘 := by gcongr
    _ = (𝒓^7*(2*Mica.price a 𝒘 𝛈)+1)*𝒘 := by ring
    _ ≤ (𝒓^7*(𝒓^2*(y^2/2*𝑰₁+addition a))+1)*𝒘 := by
      exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left
        (s.price_high ha hu) (pow_pos hr 7).le) le_rfl) hw.le
    _ = (𝒓^9*(y^2/2*𝑰₁+addition a)+1)*𝒘 := by ring
    _ ≤ (𝑲₀*y^2)*𝒘 := mul_le_mul_of_nonneg_right (s.inflated ha) hw.le
    _ = _ := by rw [s.density_id];field_simp

end Base

end Ruler
end Moat
