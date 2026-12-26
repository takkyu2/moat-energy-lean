module

public import Moat.RulerReturn
public import Moat.RulerBook

/-! # Charging the return term to the depleted occupation only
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
namespace Base
variable (s : Base L x y)
include s

theorem factor_loss (hy : ample a y) : Range s (Skein.lossFactor a) 0 0 0 3 :=
  (s.unit.add ((s.C (34*4^8)).mul (s.fixed hy.1))).adapt

theorem extra (hy : ample a y) (hl : -log x ≤ y^2) : 𝒆₁ ≤ 𝒘 := by
  have hr := (s.C (4^4)).mul (s.returning θ p hy hl)
  have he := (((s.C 2).mul s.dilation).mul s.remote).mul hr
  exact ((s.factor_loss hy).mul he).le s.width

theorem tails (hy : ample a y) (hl : -log x ≤ y^2) :
    Range s 𝚻 0 (-800) 0 55000000000 := by
  have hb := s.principal θ p
  have hd := s.returning θ p hy hl
  have hh := ((s.C 6).mul (s.dilation.pow 2)).div s.remote
  have hp := ((s.C (4^6)).mul hb).mul (s.C 2)
  have hu := ((s.C (4^6)).mul hd).mul (s.unit.div s.density)
  have hq := (s.C 2).add ((s.C 2).mul ((s.mirror.div (s.C 2)).pow 2))
  have hv := ((s.C (4^8)).mul hd).mul (hq.div s.density)
  exact ((s.factor_loss hy).mul (hh.mul ((hp.add hu).add hv))).adapt

theorem depleted (hy : ample a y) (hl : -log x ≤ y^2) {f : ℝ} (hf : f ≤ x^1601*𝑽) :
    𝚻*(64*(𝒇₁*f)) ≤ 𝒆/𝒘*𝑽 := by
  have h := s.tails (θ:=θ) (p:=p) hy hl
  have ht := (s.C 64).mul (s.square_price.mul ((s.axis.pow 1601).mul s.volume_bound))
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf s.square_price.pos.le)
    (by norm_num : (0:ℝ) ≤ 64)
  exact (mul_le_mul_of_nonneg_left he h.pos.le).trans
    ((h.mul ht).le ((s.tolerance.div s.width).mul s.volume_bound))

end Base

end Ruler
end Moat
