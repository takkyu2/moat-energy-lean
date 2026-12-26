module

public import Moat.LaurelCharge
public import Moat.RulerFinite

/-! # Cost of the projected symbol on dilute lattices
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Laurel
open Moat.Ruler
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
local notation "𝚻" => Quill.tails a 𝒓 𝒉 𝒏 (Hazel.cost 𝒛)
    (Quill.returnCost 𝒛 𝒓) (𝑭/2)
local notation "𝒆₁" => Quill.extra a 𝒓 𝒉 (Quill.returnCost 𝒛 𝒓)
local notation "𝒇₁" => ((102*𝒇*L)^2)
local notation "𝑲₀" => (𝑰₁/2+buffer a/y^2)
local notation "𝒦" => (𝑲₀/𝒘)
variable [NeZero L] {ψ : Wave (Site L)} {s : Base L x y}
local notation "𝑽₀" => ((1+10*𝒆)/2*𝑽)
local notation "𝑪" => Truncated.cost a ψ
local notation "𝑭₀" => (√(𝒦*𝑽₀+𝒆/𝒘*𝑽)*√𝑪)
local notation "𝜀" => (32*𝒆+y^(-4:ℤ))

local notation "𝓜" => (coefficient*(𝒆/𝒘*𝑽))

omit [NeZero L] in
theorem depleted (s : Base L x y) (ha : 0 ≤ a) (hy : ample a y) (hl : -log x ≤ y^2)
    {f : ℝ} (hf₀ : 0 ≤ f) (hf : f ≤ x^1601*𝑽) :
    𝚻*(64*(𝒇₁*f)) ≤ 𝓜 := by
  have he := enlarge ha s.remote.pos (s.principal θ p).pos.le (s.returning θ p hy hl).pos.le
    s.density.pos (𝑭/2) 𝒓
  have hh := s.depleted (θ:=θ) (p:=p) hy hl hf
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 64*(𝒇₁*f))).trans ?_
  rw [mul_assoc coefficient]
  exact mul_le_mul_of_nonneg_left hh (zero_le_one.trans coefficient_one)

theorem cost_le {A Q H D F c v r b : ℝ} (hv : 0 < v) (hr : 1 ≤ r) (hb : 0 ≤ b) (hh : 0 ≤ H) (he : D ≤ F) :
    √(A*Q+D - r*((1+b)/v*H))*√c ≤ √(A*Q+F - H/v)*√c := by
  refine mul_le_mul_of_nonneg_right (sqrt_le_sqrt
    (sub_le_sub (add_le_add le_rfl he) ?_)) (sqrt_nonneg _)
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hr)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hh (le_add_of_nonneg_right hb)) hv.le

end Laurel
end Moat
