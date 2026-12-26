module

public import Moat.RulerStart
public import Moat.RulerBook
public import Moat.TrellisReplace

/-! # Unit-volume coefficients of the two geometric sums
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
variable {a h : ℝ} {j n : ℕ}
local notation "𝒲" => Trellis.Widths L h 𝒖 𝝉 𝒂 (3*𝛔) 𝒔 j n 𝑱
local notation "𝑻" => (4^n*𝝉)
local notation "𝑪" => Conduit.frameBudget
local notation "𝑯" => (2*𝛂)
local notation "𝒢" => (4*(Axial.fee 1/𝒕₁^2+𝑭*𝒃₀/𝒏))
local notation "𝑫₁" => (Patchwork.budget 𝑯 𝑪/𝒔)
local notation "𝑸" => Trellis.baseCost L 𝑯 𝑪 𝑩 𝜈 𝒔 𝑻
local notation "𝑹₁" => Trellis.rate L 𝑯 𝑫₁ 𝜈 𝒖
local notation "𝑶" => Trellis.outerCost L 𝑯 𝒓 𝑫₁ 𝜈 𝒂 (3*𝛔)
local notation "𝓚" => Trellis.charge L N j n 𝑱 𝑯 𝒓 𝑪 𝑩 𝜈 𝒔 h 𝒖 𝝉 𝒂 (3*𝛔)
namespace Base
variable (s : Base L x y)
include s

theorem radial_gain : Range s (Patchwork.gain 𝑯) 0 0 0 200003 :=
  (s.C (10^14)).mul s.factor

theorem radial_budget (hy : ample a y) :
    Range s (Patchwork.budget 𝑯 𝑪) 0 0 (-1) 200004 :=
  ((s.C (10^6)).mul s.factor).mul (s.budget hy)

theorem radial_total (hy : ample a y) :
    Range s (Patchwork.total 𝑯 𝑪 𝑩) 0 0 (-1) 400009 := by
  have hh := ((s.C 128).mul (s.budget hy)).mul s.ratio
  have he := ((s.C (10^7)).mul s.radial_gain).mul (s.radial_budget hy)
  exact (hh.add he).adapt

theorem central (hy : ample a y) (w : 𝒲) (ht : 𝑻 ≤ 4*(4*𝒂)) :
    Range s 𝑸 1 0 (-1100000000) (-490000000) := by
  have ht' := ((s.C 4).mul s.target).weaken w.central ht
    ((s.C 4).mul ((s.C 4).mul s.target))
  have he := (ht'.div s.radial).sqrt.add (s.population.div s.radial)
  exact (((s.radial_total hy).mul s.volume_bound.sqrt).mul he).adapt

theorem band_cost (hy : ample a y) :
    Range s 𝑫₁ 0 (-800) (-1000000001) (-999799996) :=
  (s.radial_budget hy).div s.radial

theorem motion_cost (hy : ample a y) :
    Range s 𝑹₁ 1 0 (-1100000000) (-990000000) := by
  have hb := (s.C 64).mul (s.radial_gain.mul (s.band_cost hy))
  exact ((hb.mul (s.shift.add s.population)).mul s.volume_bound.sqrt).adapt

theorem outer_fee : Range s (Trellis.fee 𝒂 (3*𝛔) 𝜈) 0 0 (-11000000) (-9900000) :=
  ((((s.C 3).mul s.floor).div s.target).sqrt.add (s.population.div s.target)).adapt

theorem outer_rate (hy : ample a y) :
    Range s 𝑶 1 0 (-11000000) (-9000000) := by
  have hb := (s.C 64).mul (s.radial_gain.mul (s.band_cost hy))
  have hp := (hb.mul (s.target.add s.population)).mul s.volume_bound.sqrt
  have he := s.radial_gain.mul (s.dilation.mul s.pi).sqrt
  exact (hp.add ((he.mul s.outer_fee).mul s.volume_bound.sqrt)).adapt

theorem main_weight : Range s 𝒢 0 (-800) 17 21 := by
  have hf := s.C (Axial.fee 1) (by norm_num [Axial.fee,Axial.extent])
    (by norm_num [Axial.fee,Axial.extent])
  have hh := (s.mirror.mul s.window_fee).div s.density
  exact ((s.C 4).mul ((hf.div (s.damp.pow 2)).add hh)).adapt

end Base

end Ruler
end Moat
