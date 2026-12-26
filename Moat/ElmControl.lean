module

public import Moat.ElmTariff
public import Moat.ElmMoment

/-! # Vanishing occupation costs for the additional trimer field
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Elm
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
local notation "𝑭₀" => (√(𝒦*𝑽₀+𝒆/𝒘*𝑽)*√𝑪)
local notation "𝜀" => (32*𝒆+y^(-4:ℤ))

variable {n : ℕ}
local notation "𝔘" => primary s θ p n
local notation "𝔙" => rear s θ p n
local notation "𝑼" => Stem.input 𝒓 𝔘 ψ
local notation "𝔜" => total s θ p n ψ
local notation "𝔏" => loss s θ p n ψ
local notation "𝔓" => (profile L x y)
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

theorem control (c : Choice s θ p) (pw : Plateau.Window 𝒔 p 𝒆 𝒁)
    (ha : 0 ≤ a) (hy : ample a y) (hs : spans y C) (hl : -log x ≤ y^2)
    (q : Particles s N) (hψ : State .hard N ψ) (he : kinetic ψ ≤ x^4000*𝑽) :
    leftover a 𝒓 𝒉 𝒇 𝑫₀ 𝑺 𝑾₁ ≤ 𝒆/𝒘*𝑽/2 ∧
    Azalea.small a 𝒓 𝒇 𝑫₁ 𝑾₁ ≤ 𝒆^2/𝒘*𝑽 := by
  obtain ⟨hr,-,hh,hf⟩ := Myrtle.result (n:=n) c pw hl q hψ he
  obtain ⟨hd,hd'⟩ := tariff c hy hs hl
  have hv := s.volume_bound.div s.density
  have he₁ := (s.power (-1000000000000)).mul hv
  have he₂ := (s.unit.div (s.axis.pow 48)).mul hv
  have ht := (s.C 2).mul s.dilation
  have hq := (s.C 6).mul (s.dilation.pow 2)
  constructor
  · have h₀ := (ht.mul s.remote).mul (((s.C (4^4)).mul hd).mul hv)
    have h₁ := ((s.C (4^6)).mul hd).mul he₁
    have h₂ := ((s.C (4^8)).mul hd).mul he₁
    exact (Elm.high ha s.dilation.pos.le s.remote.pos hd.pos.le hr hh).trans
      (((s.factor_loss hy).mul (h₀.add ((hq.div s.remote).mul (h₁.add h₂)))).le
        (((s.tolerance.div s.width).mul s.volume_bound).div (s.C 2)))
  have h₀ := (ht.mul s.unit).mul (((s.C (4^4)).mul hd').mul hv)
  have h₁ := ((s.C (4^6)).mul hd').mul he₂
  have h₂ := ((s.C (4^8)).mul hd').mul he₂
  have h₃ := ((s.C 2).mul (s.dilation.pow 2)).mul (hd'.mul hv)
  have h₄ := s.unit.add ((s.C 9).mul (s.fixed hy.1))
  exact (Elm.low ha s.dilation.pos.le hd'.pos.le hr hf).trans
    ((h₄.mul (h₃.add (h₀.add ((hq.div s.unit).mul (h₁.add h₂))))).le
      (((s.tolerance.pow 2).div s.width).mul s.volume_bound))

omit [NeZero L] in
theorem depleted (c : Choice s θ p) (hy : ample a y) (hs : spans y C) (hl : -log x ≤ y^2)
    {f : ℝ} (hf : f ≤ x^1601*𝑽) :
    𝚺*(64*(𝒇₁*f)) ≤ 𝒆/𝒘*𝑽/2 := by
  have h := (Elm.major c hy hs hl).2
  have ht := (s.C 64).mul (s.square_price.mul ((s.axis.pow 1601).mul s.volume_bound))
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf s.square_price.pos.le)
    (by norm_num : (0:ℝ) ≤ 64)
  exact (mul_le_mul_of_nonneg_left he h.pos.le).trans
    ((h.mul ht).le (((s.tolerance.div s.width).mul s.volume_bound).div (s.C 2)))

end Elm
end Moat
