module

public import Moat.RulerFrost
public import Moat.RulerMeadow

/-! # Uniform errors per angular interval and at the tips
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
namespace Base
variable (s : Base L x y)
include s

theorem kinetic_scale : Exact s 𝛋 0 2000 0 := s.axis.pow _
theorem allowance : Exact s 𝑷 0 1600 (-60) := s.monomial _ _
theorem fraction : Exact s 𝛀 0 1600 (-800) :=
  (s.axis.pow 4000).div (s.cap.pow 2)
theorem tip_loss : Range s 𝛅 0 1600 (-800) (-799) :=
  ((s.axis.pow 1601).add s.fraction).adapt

theorem frost_amount : Range s 𝑭₁ 0 1600 (-11000) (-9000) := by
  have hd := (((s.C 2560000).mul s.energy).mul s.population).mul s.separator
  have hx := (s.budget_steps.mul s.energy).mul ((s.split.add s.population).mul s.separator)
  have hy := (s.radial.mul s.radial.sqrt).mul (s.radial.add s.population)
  exact (hd.add (((s.C (2*10^170)).mul s.gain).mul (hx.add hy))).adapt

theorem all_rows {n : ℕ} (hn : n ≤ 𝑱) : 4*n*𝑭₁ ≤ 𝑷 := by
  have hh := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hn)
    (show (0:ℝ) ≤ 4 by norm_num)
  exact (mul_le_mul_of_nonneg_right hh s.frost_amount.pos.le).trans
    ((((s.C 4).mul (s.ceiling 4)).mul s.frost_amount).le s.allowance)

end Base

end Ruler
end Moat
