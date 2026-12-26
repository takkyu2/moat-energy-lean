module

public import Moat.RulerFilters
public import Moat.AegisResponse

/-! # The budget, the local charges and the penalty of the main filter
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

theorem square_price :
    Range s ((102*𝒇*L)^2) 0 (-1600) 5000000000 5000000004 :=
  (((s.C 102).mul s.localization).mul s.box_bound).pow 2

theorem improved :
    Range s 𝑾 0 1 5000000000 5000000004 :=
  s.square_price.mul (s.axis.pow _)

theorem local_price :
    Range s (Aegis.price L 𝒇) 0 (-1600) 5000000000 5000000006 :=
  (s.C (2^32)).mul (s.square_price.mul (s.C (20000000^4)))

theorem kappa : Range s 𝒌 0 1600 (-760) (-758) :=
  ((s.C 2).mul (s.weight.pow 2)).mul s.tip_loss

theorem high (θ p : ℝ) :
    Range s (Sap.highCost (sizes L x y θ p)) 0 0 99997 100005 := by
  have h := (s.C (2^2)).div (((s.C 4).mul s.pi).mul ((s.C 2).mul s.cross))
  exact ((s.C 2).mul ((s.dilation.pow 3).mul h)).adapt

theorem lambda (θ p : ℝ) :
    Range s (Sap.highCost (sizes L x y θ p)*(2*𝒏)) 0 1600 99997 100006 :=
  (s.high θ p).mul ((s.C 2).mul s.density)

theorem main_budget : 𝒌+𝒕₁^2*𝝀+𝒏*𝑾 ≤ 𝒆*𝒏 := by
  have hp := s.kappa.add ((s.damp.pow 2).mul (s.lambda θ p))
  exact (hp.add (s.density.mul s.improved)).le (s.tolerance.mul s.density)

theorem penalty :
    𝘿*𝒌+𝒕₁^2*(Axial.fee 10*(𝘿*𝝀))+𝒏*Aegis.price L 𝒇*x^1601 ≤ 𝒆*𝒏 := by
  have hd := s.C (20000000^4)
  have he := s.C (Axial.fee 10) (by norm_num [Axial.fee,Axial.extent])
    (by norm_num [Axial.fee,Axial.extent])
  have hp := (hd.mul s.kappa).add ((s.damp.pow 2).mul (he.mul (hd.mul (s.lambda θ p))))
  exact (hp.add ((s.density.mul s.local_price).mul (s.axis.pow 1601))).le
    (s.tolerance.mul s.density)

end Base

end Ruler
end Moat
