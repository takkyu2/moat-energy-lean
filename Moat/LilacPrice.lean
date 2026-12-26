module

public import Moat.LilacSmall

/-! # A principal price with a sharp logarithmic clock
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Lilac
open Moat.Ruler Moat.Clove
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
variable [NeZero L] {ψ : Wave (Site L)} {s : Base L x y}
local notation "𝑽₀" => ((1+10*𝒆)/2*𝑽)
local notation "𝑪" => Truncated.cost a ψ
variable {K M₁ P₀ : ℝ} {n : ℕ}
local notation "𝑭₀" => (√(K*𝑽₀+𝒆/𝒘*𝑽 + 𝒓^2*M₁)*√𝑪)
local notation "𝔙" => Laurel.rear s θ p n
local notation "𝔓" => channel a 𝒓 𝒛 (pieces L 𝒗) (pieces L (𝒔/16)) 𝒁 𝔙 ψ
local notation "𝜀" => (32*𝒆+y^(-4:ℤ))

variable {q ξ τ ε d t : ℝ}
local notation "𝓒" => Clove.price 𝒛 a 𝛈 ξ 𝒓
local notation "𝓐" => Wren.accurate (s:=s) (θ:=θ) (p:=p) (n:=n) (ψ:=ψ)
  (τ:=t) (C:=1/q^6) (ε:=ε)
set_option maxHeartbeats 800000

def addition (a ξ : ℝ) := (ξ+3*π*a)*Contour.phaseI+3*ξ

def price (a ξ y : ℝ) :=
  (1+y^(-8:ℤ))^9*(Contour.phaseI/2 + addition a ξ/y^2)

theorem positive (ha : 0 ≤ a) (he : 0 ≤ ξ) : 0 ≤ addition a ξ := by
  have := Contour.phaseI_pos
  unfold addition;positivity

local notation "𝑷₀" => (price a ξ y/𝒘)

omit [NeZero L] in
theorem room (s : Base L x y) (ha : 0 ≤ a) (he : 0 ≤ ξ) :
    𝒓^9*(𝑰₁/2) ≤ price a ξ y := by
  have hr := s.dilation.pos
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (div_nonneg (positive ha he)
    (sq_nonneg _))) (pow_pos hr 9).le

omit [NeZero L] in
theorem low (s : Base L x y) (ha : 0 ≤ a) (hy : ample a y) (he : 0 ≤ ξ) :
    𝒓*((1+a*(𝒃*𝒘)^2)*𝑳) ≤ 𝑷₀ := by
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
    _ ≤ _ := div_le_div_of_nonneg_right (room s ha he) hw.le

omit [NeZero L] in
theorem high (s : Base L x y) (ha : 0 ≤ a) (he : 0 ≤ ξ)
    (ht : log (1/𝒘) ≤ y^2/2+ξ) :
    2*((log (1/𝒘)+3*π*a)*Mica.leading 𝛈 + ξ) ≤
      𝒓^2*(y^2/2*𝑰₁+addition a ξ-ξ) := by
  have hp := Contour.phaseI_pos
  have hh := s.tolerance_integral.pos
  have hm : 0 < Mica.leading 𝛈 := by unfold Mica.leading;positivity
  have hu := mul_le_mul (add_le_add ht (le_refl (3*π*a))) s.leading_bound hm.le (by positivity)
  have hv := mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=2) s.stretch.le) he
  unfold addition
  linarith only [hu,hv]

end Lilac
end Moat
