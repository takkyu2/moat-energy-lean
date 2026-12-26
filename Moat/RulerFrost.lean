module

public import Moat.RulerFees
public import Moat.RulerFixed
public import Moat.RulerCedar
public import Moat.FrostBound

/-! # Exchanged rows and the logarithmic factor in the high-pair estimate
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
namespace Base
variable (s : Base L x y)
include s

theorem frost_price : 4*(1/𝒃₁^2 + 𝑭 * (𝑩*128000) * 𝜈^2 / 𝒂₀) ≤ 𝑮^2 := by
  have ha := s.unit.div (s.multiplier.pow 2)
  have hb := ((s.mirror.mul (s.ratio.mul (s.C 128000))).mul
    (s.population.pow 2)).div s.private_mass
  exact ((s.C 4).mul (ha.add hb)).le (s.gain.pow 2)

theorem frost_cost {a : ℝ} (h : ample a y) (hl : -log x ≤ y^2) :
    Frost.requirement 𝛔 ≤ 𝑲^2 := by
  have hc := ((s.C 4).div s.pi).add (s.C (16*10^70))
  have hd := (s.C 2).mul (hc.mul (s.unit.add (s.log_band hl)))
  have he := (s.six h).mul (s.C (4^6*(1*1)))
  exact ((s.C (4*(2+24*4^6))).mul (he.mul hd)).le (s.budget_steps.pow 2)

theorem height (hl : -log x ≤ y^2) : 3 ≤ 4^𝑱*𝒎 :=
  s.steps hl s.energy.pos (((s.C 3).mul (s.axis.pow 2000)).le s.energy)

end Base

namespace Choice
variable {s : Base L x y} (c : Choice s θ p)
include c

theorem scales {a : ℝ} (h : ample a y) (hl : -log x ≤ y^2) :
    Frost.Scales 𝑰 𝑱 θ 𝒔 𝒘₁ 𝛔 (3*𝛂) 𝜈 𝑫 𝒓 𝒂₀ 𝒃₁ 𝑩 𝑮 𝑲 := by
  have hd := s.separator.pow 2
  exact ⟨s.population.pos,(s.population.pow 2).le (s.radial.mul (c.tilt.pow 2)),
    s.separator.pos.le,s.unit.le (s.radial.mul hd),
    ((s.C 3).mul s.cross).sqrt.le (s.split.mul hd),s.stretch_le,s.gain.pos.le,s.frost_price,
    ((s.ceiling 4).sqrt.add s.unit).le s.budget_steps,s.frost_cost h hl⟩

end Choice

end Ruler
end Moat
