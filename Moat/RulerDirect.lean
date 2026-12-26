module

public import Moat.RulerNumber
public import Moat.RulerFees
public import Moat.RulerFixed
public import Moat.RulerTune
public import Moat.FurrowDirect

/-! # Sharp low-mode coefficient and the direct replacement error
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
namespace Base
variable (s : Base L x y)
include s

theorem leading (hy : ample a y) : Range s (Mica.leading 𝛈) 0 0 (-2) 1 := by
  have hu := s.tolerance_integral.le (s.unit.div (s.C 2))
  have hp : 1/2 ≤ 1/2+𝛈 := le_add_of_nonneg_right s.tolerance_integral.pos.le
  have he := (s.unit.div (s.C 2)).weaken hp (by linarith only [hu] : 1/2+𝛈 ≤ 1) s.unit
  exact he.mul (s.phase hy)

theorem simple_price (hy : ample a y) : Range s 𝑳 0 (-800) (-1) 2 :=
  (s.leading hy).div s.width

theorem width_log (hl : -log x ≤ y^2) : Range s (log (1/𝒘)) 0 0 0 4 := by
  have he := Real.log_le_log (s.unit.div s.width).pos (one_div_le_one_div_of_le s.floor.pos s.narrow)
  exact s.unit.weaken s.log_width (he.trans (s.log_bounds hl).2) (s.log_base.pow 4)

theorem price_broad (hy : ample a y) (hl : -log x ≤ y^2) :
    𝒀 ≤ log (1/𝒘)*𝒃₀ := by
  have hd := (s.width_log hl).add (((s.C 3).mul s.pi).mul (s.fixed hy.1))
  have hc := (s.pi.mul (s.C (10^70))).mul (s.C (66*108000))
  have hp := (hd.mul (s.leading hy)).add hc
  exact ((s.dilation.pow 3).mul (hp.mul s.width)).le ((s.width_log hl).mul s.window_fee)

theorem direct_cost (θ p : ℝ) (hy : ample a y) :
    Range s (Furrow.normal (sizes L x y θ p) 𝑳) 0 (-2000) 2500000000 2501000000 := by
  have hh := (s.C 4).mul (((s.C 2).mul s.cross).inv.div s.width)
  have ht := ((s.C 32).mul (s.simple_price hy).sqrt).div s.shift
  exact (hh.mul ht).adapt

end Base

namespace Particles
variable {s : Base L x y} (q : Particles s N)
include q

theorem direct (hy : ample a y) : Range s 𝑭₂ 2 (-800) (-20) (-9) := by
  have hf := ((s.C 3).mul s.tolerance).pow 2
  have hd := (((s.C 4).mul s.dilation).mul hf).mul ((s.simple_price hy).mul s.volume_bound)
  have he := ((s.C (4000000^2)).mul hf).mul q.number
  exact (hd.add ((s.direct_cost θ p hy).mul he)).adapt

theorem direct_error (hy : ample a y) {e : ℝ} (he : e ≤ x^4000*𝑽) :
    √(𝑭₂*e) ≤ y^(-4:ℤ)*𝑹 := by
  have hh := q.direct (θ:=θ) (p:=p) hy
  exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left he hh.pos.le)).trans
    ((hh.mul s.ceiling_energy).sqrt.le ((s.power (-4)).mul s.total))

end Particles

end Ruler
end Moat
