module

public import Moat.MyrtleGrid
public import Moat.MyrtleSum

/-! # Guarded secondary input on both complete and depleted mode sets
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Myrtle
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


theorem result (c : Choice s θ p) (pw : Plateau.Window 𝒔 p 𝒆 𝒁)
    (hl : -log x ≤ y^2) (q : Particles s N) (hψ : State .hard N ψ)
    (he : kinetic ψ ≤ x^4000*𝑽) :
    Skein.raw 𝑾₁ ≤ 𝒗₁ ∧ Skein.raw (𝑾₁ - 𝑻) ≤ 𝝐*𝒗₁ ∧
    Skein.single 𝒇 𝑯₁ 𝑾₁ + Skein.pair 𝒇 𝑯₁ 𝑾₁ ≤ 𝝐*𝒗₁ ∧
    Skein.single 𝒇 𝑯₂ 𝑾₁ + Skein.pair 𝒇 𝑯₂ 𝑾₁ ≤ (1/x^48)*𝒗₁ := by
  have hu := size (n:=n) c pw hl q hψ
  have hB := s.power 1000000000000
  have hD := s.power (-1000000000000)
  have hF := s.axis.pow 12
  have hG := s.unit.div (s.axis.pow 48)
  refine ⟨(raw_le ..).trans hu, (distance ..).trans ?_,
    combined hD.pos (s.unit.le (hD.mul (hB.pow 2))) (s.unit.le (hD.mul (hB.pow 4)))
      ((high ..).trans hu),
    combined hG.pos (s.unit.le (hG.mul (hF.pow 2))) (s.unit.le (hG.mul (hF.pow 4)))
      ((allModes ..).trans hu)⟩
  have ho := Facet.depleted hψ s.xpos s.tiny s.sub q.high_count he
  have hf := (Spectral.occ_le hψ (univ \ (∅ : Finset (Site L)))).trans q.high_count
  have hm (S : Finset (Site L)) {R : ℝ} (h : Spectral.occ ψ (univ \ S) ≤ R) :
      Skein.single 𝒇 (Aegis.main 𝑰 𝒓 S) 𝑻 ≤ 4*(1/𝒏*(𝒇₁*R)) :=
    (windows c pw hl S).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (sq_nonneg _))
        (s.unit.div s.density).pos.le) (by norm_num))
  refine (add_le_add (mul_le_mul_of_nonneg_left (hm _ ho) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (hm _ hf) (sq_nonneg _))).trans ?_
  have hw := (((s.C 102).mul s.localization).mul s.box_bound).pow 2
  have hv := s.unit.div s.density
  have h₁ := (s.C 4).mul (hv.mul (hw.mul ((s.axis.pow 1601).mul s.volume_bound)))
  have h₂ := (s.C 4).mul (hv.mul (hw.mul (((s.C 2).mul s.density).mul s.volume_bound)))
  exact (((hB.pow 2).mul h₁).add ((hF.pow 2).mul h₂)).le (hD.mul (s.volume_bound.div s.density))

end Myrtle
end Moat
