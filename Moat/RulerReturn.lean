module

public import Moat.RulerDirect
public import Moat.QuillError

/-! # Controlling both return multipliers without an extra loss of density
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

theorem full_band : Range s 𝑾 0 800 9999999 10000000 :=
  (s.C 2).mul (s.extent.mul s.width)

theorem low_norm : Range s 𝑵 0 (-1600) 200000 200002 :=
  ((((s.C 2).mul s.cross).inv.div s.width).pow 2)

theorem ripple : Range s (Vane.ripple 8 𝑵 𝑾) 0 0 0 20300000 := by
  have hx := (s.C (4^8)).mul ((s.full_band.pow 2).mul s.low_norm)
  have hh := (s.C 2).mul ((s.C ((-1:ℝ)^2)).mul hx)
  exact ((s.C (4^8)).mul (s.unit.mul (((s.C 2).mul s.unit).add hh))).adapt

theorem high_norm : Range s 𝑴 0 0 0 21000000 :=
  ((s.C (4^8)).mul (s.ripple.mul (s.unit.div ((s.C 2).mul s.cross)))).adapt

theorem rail : Range s (Tray.railCost 8 (4^8) (𝒓*π) 𝑴) 0 0 0 22000000 := by
  have hc := s.C (4^8)
  exact (hc.mul (hc.mul (hc.mul ((s.dilation.mul s.pi).mul s.high_norm)))).adapt

theorem cross_log (hl : -log x ≤ y^2) : Range s (log (1/𝛂)) 0 0 0 4 := by
  have he := Real.log_le_log (s.unit.div s.cross).pos
    (one_div_le_one_div_of_le s.floor.pos (s.floor.le s.cross))
  have hp := Patchwork.log_four.trans (Real.log_le_log (by norm_num)
    ((s.C 4).le (s.unit.div s.cross)))
  exact s.unit.weaken hp (he.trans (s.log_bounds hl).2) (s.log_base.pow 4)

theorem return_rate (hl : -log x ≤ y^2) :
    Range s (Tray.rate 𝛂 𝛔 𝑾) 0 0 0 4100000000 := by
  have h := (s.log_band hl).div (s.pi.mul s.cross)
  have he := (((s.floor.add s.full_band).div s.floor).pow 2).mul (s.unit.add (s.cross_log hl))
  exact (h.add (((s.C (10^70)).div s.cross).mul he)).adapt

theorem returning (θ p : ℝ) (hy : ample a y) (hl : -log x ≤ y^2) :
    Range s (Quill.returnCost (sizes L x y θ p) 𝒓) 0 800 0 4200000000 := by
  have hv := ((s.C 8).mul s.full_band).mul (s.return_rate hl)
  exact ((s.C 10).mul (((s.eight hy).mul s.rail).mul hv)).adapt

theorem principal (θ p : ℝ) :
    Range s (Quill.directCost (sizes L x y θ p)) 0 (-800) 0 11000000 := by
  have hh := (s.C (4^(3*6))).mul ((s.C 2).mul s.low_norm)
  exact (((s.C 8).mul s.full_band).mul hh).adapt

end Base

end Ruler
end Moat
