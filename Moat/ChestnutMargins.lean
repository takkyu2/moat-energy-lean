module

public import Moat.ElmFinite
public import Moat.ElmFrames
public import Moat.LilacGrid
public import Moat.LilacPrice

/-! # All geometric cutoffs on the actual density scales
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Chestnut
open Moat.Myrtle Moat.Shear Moat.EdgeMask
open Moat.Laurel Moat.Ruler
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
variable {K M₁ P₀ : ℝ}
local notation "𝑭₀" => (√(K*𝑽₀+𝒆/𝒘*𝑽 + 𝒓^2*M₁)*√𝑪)
local notation "𝜀" => (32*𝒆+y^(-4:ℤ))

variable {n : ℕ}
local notation "𝔘" => primary s θ p n
local notation "𝔙" => rear s θ p n
local notation "𝑼" => Stem.input 𝒓 𝔘 ψ
local notation "𝔜" => total s θ p n ψ
local notation "𝔏" => loss s θ p n ψ
local notation "𝔓₀" => (profile L x y)
local notation "𝓟" => Axial.clip (pieces L 𝒗) θ 𝒕

local notation "𝑻" => Flux.incoming 𝒓 𝔙 ψ
local notation "𝑺" => Facet.tips L x
local notation "𝑯₁" => Aegis.main 𝑰 𝒓 𝑺
local notation "𝑯₂" => Aegis.main 𝑰 𝒓 (∅ : Finset (Site L))
local notation "𝒍" => (y^(1000000000000:ℤ))
local notation "𝒎₁" => (x^12)
local notation "𝑾₁" => trim 𝒇 𝒍 𝒎₁ 𝑯₁ 𝑯₂ 𝑻
local notation "𝒗₁" => (𝑽/𝒏)
local notation "𝝐" => (y^(-1000000000000:ℤ))
set_option maxHeartbeats 1600000


variable {C : ℝ}
local notation "𝑫₀" => (Quill.returnCost 𝒛 𝒓+Tansy.major 𝒛 C)
local notation "𝑫₁" => (Tansy.minor 𝒛 C)
local notation "𝚺" => Quill.tails a 𝒓 𝒉 𝒏 (Quill.directCost 𝒛) 𝑫₀ (𝑭/2)
local notation "𝓔" => Quill.extra a 𝒓 𝒉 𝑫₀


variable {φ : Momentum → ℝ}
local notation "𝔓" => Elm.channel C φ 𝑾₁ a 𝒓 𝒛 (pieces L 𝒗) (pieces L (𝒔/16)) 𝒁 𝔙 ψ

variable {q ξ τ ε d t : ℝ}
local notation "𝓒" => Clove.price 𝒛 a 𝛈 ξ 𝒓
local notation "𝓐" => Wren.accurate (s:=s) (θ:=θ) (p:=p) (n:=n) (ψ:=ψ)
  (τ:=t) (C:=1/q^6) (ε:=ε)
local notation "𝑷₀" => (Lilac.price a ξ y/𝒘)
local notation "𝓑" => ((Pecan.limit φ + ξ)*(𝒘/𝒏*𝑽))
local notation "𝒁₁" => pieces L 𝒗
local notation "𝒈₁" => Iris.field (s:=s) (θ:=θ) (p:=p) (n:=n) (ψ:=ψ) (τ:=t)
local notation "𝓞" => Onyx.Estimate (s:=s) (θ:=θ) (p:=p) (n:=n) (ψ:=ψ) (τ:=t)
local notation "𝓣" => Tansy.discrepancy 𝒏 (Cloud.part L 𝒖) 𝒁₁ 8 𝑾₁ 𝒈₁
local notation "𝛽" => (𝒘/(32*C))
local notation "𝜹" => (2*((8:ℕ):ℝ)*𝒖)
local notation "𝜂" => (C*(𝒘⁻¹*(12*(2*𝜹))))

omit [NeZero L] in
theorem margins (c : Choice s θ p) (hC : spans y C) (he : ε ≤ 1/(64*C)) :
    4*C ≤ 1/x ∧ 3*𝛔 < 𝛽 ∧ 8*(C*𝒘) ≤ 𝛂/4 ∧
    4*C*Sage.slide C ε x ≤ 1 ∧ 4*x^350 ≤ 1/8 ∧ 8*(C*𝒘)+𝜹 ≤ 1/4 ∧
    2*C*(2*𝛽+𝜹+ε*𝒘+4*x^350*(4*(C*𝒘))) ≤ 𝒘 ∧
    (𝒛).θ/64+8*(C*𝒘)+𝜹 ≤ 𝛂/2 := by
  have hc := s.fixed hC
  have hb := s.width.div ((s.C 32).mul hc)
  have hr := (s.C 8).mul (hc.mul s.width)
  have hx := (s.C 4).mul (s.axis.pow 350)
  have hd := s.unit.div ((s.C 64).mul hc)
  have hi := s.width.pos
  refine ⟨((s.C 4).mul hc).le (s.unit.div s.axis),
    lt_of_lt_of_le (by linarith only [s.floor.pos]) (((s.C 4).mul s.floor).le hb),
    hr.le (s.cross.div (s.C 4)),?_, hx.le (s.unit.div (s.C 8)),
    (hr.add s.motion).le (s.unit.div (s.C 4)),?_,
    (((c.angle.div (s.C 64)).add hr).add s.motion).le (s.cross.div (s.C 2))⟩
  · have hh := (hx.mul ((s.C 4).mul hc)).le hd
    have ht := mul_le_mul_of_nonneg_left (add_le_add he hh) ((s.C 4).mul hc).pos.le
    have hp := hc.pos
    exact ht.trans (by field_simp; linarith only [hp])
  have hu := s.motion.le hb
  have hh := (hx.mul ((s.C 4).mul (hc.mul s.width))).le hb
  have ht := mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (add_le_add (le_refl (2*𝛽)) hu) (mul_le_mul_of_nonneg_right he hi.le)) hh)
    ((s.C 2).mul hc).pos.le
  have hp := hc.pos
  exact (show 2*C*(2*𝛽+𝜹+ε*𝒘+4*x^350*(4*(C*𝒘))) ≤
      2*C*(2*𝛽+𝛽+1/(64*C)*𝒘+𝛽) from ht).trans (by
    have := s.pos
    have hx := s.xpos
    field_simp
    linarith only [pow_pos hx 800])

end Chestnut
end Moat
