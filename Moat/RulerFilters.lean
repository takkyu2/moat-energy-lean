module

public import Moat.RulerRow
public import Moat.JuniperWitness
public import Moat.SapHigh
public import Moat.EscortFilter

/-! # Local projection losses on the enlarged and the inner windows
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
local notation "𝑷" => (𝒏*y^(-60:ℤ))
local notation "𝑭₁" => Frost.amount 𝒔 𝒘₁ 𝒎 𝜈 𝑫 𝑮 𝑲
local notation "𝑱₁" => y^5
local notation "𝛋" => x^2000
local notation "𝛀" => (x^4000/𝒕^2)
local notation "𝚫" => (2*((8:ℕ):ℝ)*𝒖)
local notation "𝒩" => Juniper.error x 𝜈 𝑱₁ θ 𝑨 𝒕 𝒔 𝒂 (3*𝛂) 𝚫
local notation "𝔅" => (288*θ*𝒕)
local notation "𝔈" => Escort.price 𝑰 𝒓 (10*𝒗) (3*𝛔) 𝒂₀ 𝜷₀
local notation "𝕯" => (𝑭 * (Beacon.rowCost*(𝒗*(3*𝛔)))/𝒏 + 1/𝜷^2)
local notation "𝑾" => ((102*𝒇*L)^2*x^1601)
local notation "𝝀" => (Sap.highCost 𝒛*(2*𝒏))
local notation "𝒌" => (2*𝜷^2*𝛅)
local notation "𝝀₁" => (12*𝑩*(2*𝒏))
local notation "𝘿" => (20000000:ℝ)^4
namespace Base
variable (s : Base L x y)
include s

theorem row_cost : Range s Beacon.rowCost 0 0 0 1 :=
  s.C _ (by norm_num [Beacon.rowCost,Axial.cost]) (by norm_num [Beacon.rowCost,Axial.cost])

theorem private_loss : 𝒂₀+𝜷₀^2*𝛀+𝒃₁^2*𝝀₁ ≤ 𝒆^2*𝒏 := by
  have h := ((s.C 12).mul s.ratio).mul ((s.C 2).mul s.density)
  have h' := s.private_mass.add ((s.local_weight.pow 2).mul s.fraction)
  exact (h'.add ((s.multiplier.pow 2).mul h)).le ((s.tolerance.pow 2).mul s.density)

end Base

namespace Choice
variable {s : Base L x y} (c : Choice s θ p)
include c

theorem caps_mass : Range s 𝔅 0 1600 (-600) (-598) :=
  ((s.C 288).mul c.tilt).mul s.cap |>.adapt

theorem mass : 𝑭*𝔅 ≤ 𝒄 :=
  (s.mirror.mul c.caps_mass).le s.level
theorem private_bound : 𝑭*𝔅 ≤ 𝒂₀ :=
  (s.mirror.mul c.caps_mass).le s.private_mass
theorem total_bound : 𝒓*𝔅 ≤ 𝒏 :=
  (s.dilation.mul c.caps_mass).le s.density

theorem mirror_loss : 𝕯 ≤ 𝒆^2 := by
  have hh := s.row_cost.mul (c.span.mul ((s.C 3).mul s.floor))
  exact (((s.mirror.mul hh).div s.density).add
    (s.unit.div (s.weight.pow 2))).le (s.tolerance.pow 2)

theorem escort_loss : 𝔈 ≤ 𝒆^2 := by
  have hh := (s.C 96).mul ((s.C 8).mul ((s.C 10).mul c.span))
  have he := (hh.mul ((s.C 3).mul s.floor)).mul (s.C 4000000)
  exact (((s.mirror.mul he).div s.private_mass).add
    ((s.C (4000000^3)).div (s.local_weight.pow 2))).le (s.tolerance.pow 2)
end Choice

end Ruler
end Moat
