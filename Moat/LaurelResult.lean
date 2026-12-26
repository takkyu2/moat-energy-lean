module

public import Moat.LaurelLimit
public import Moat.LaurelScalar
public import Moat.LaurelFinite
public import Moat.RulerNormalize

/-! # Finite-volume saturation at the sharp leading coefficient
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
variable {n : ℕ}
local notation "𝔘" => primary s θ p n
local notation "𝔙" => rear s θ p n
local notation "𝑼" => Stem.input 𝒓 𝔘 ψ
local notation "𝔜" => total s θ p n ψ
local notation "𝔏" => loss s θ p n ψ
local notation "𝔓" => (profile L x y)
local notation "𝓟" => Axial.clip (pieces L 𝒗) θ 𝒕
variable {D : ℝ}
local notation "𝒢" => ((2+11*𝒆)*𝑽 - 4*𝔜)
local notation "𝖊" => error a D y

theorem combined (c : Choice s θ p) (hn : n ≤ 𝑱)
    (pg : Thicket.Grid θ (3*𝛂) n) (pw : Plateau.Window 𝒔 p 𝒆 𝒁)
    (ha : 0 ≤ a) (hy : ample a y) (hl : -log x ≤ y^2) (ho : log (1/𝒘) ≤ y^2/2+1)
    (q : Particles s N) (hψ : State .hard N ψ) (he : kinetic ψ ≤ x^4000*𝑽) (hD : 0 < D)
    (hcost : 𝑪 ≤ 𝒏^2*𝒘/D*𝑽) :
    𝑰₁/8*𝒢/𝑽 + 𝒘*𝔏/𝑽^2 ≤ 𝖊 := by
  have hr : 0 < 1-2*𝜀 := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) s.half_remains
  have hk : 𝑰₁/2 ≤ 𝑲₀ := le_add_of_nonneg_right (div_nonneg (buffer_pos ha).le (sq_nonneg _))
  exact Laurel.budget s.density.pos (volume_pos L) s.width.pos hD (Truncated.positive ha ψ) hr hk
    (total_bound c pw hl q hψ) (Laurel.finite c hn pg pw ha hy hl ho q hψ he) hcost

theorem saturation (c : Choice s θ p) (hn : n ≤ 𝑱)
    (pg : Thicket.Grid θ (3*𝛂) n) (pw : Plateau.Window 𝒔 p 𝒆 𝒁)
    (ha : 0 ≤ a) (hy : ample a y) (hl : -log x ≤ y^2) (ho : log (1/𝒘) ≤ y^2/2+1)
    (q : Particles s N) (hψ : State .hard N ψ) (he : kinetic ψ ≤ x^4000*𝑽) (hD : 0 < D)
    (hcost : 𝑪 ≤ 𝒏^2*𝒘/D*𝑽) :
    (𝒢 ≤ 8*𝖊*𝑽/𝑰₁) ∧
    (𝒘*𝔏 ≤ 𝖊*𝑽^2) ∧
    (𝒘*Hazel.gap 𝒘 𝔓 𝑼 ≤ 2*𝖊*𝑽^2) ∧
    (𝒘*(∑ u, Hazel.axis 𝔓 (𝑼 u)) ≤ 𝖊*𝑽^2) := by
  have hv := volume_pos L
  have hi := Contour.phaseI_pos
  have hw := s.width.pos
  have hh := combined c hn pg pw ha hy hl ho q hψ he hD hcost
  have hq := sub_nonneg.mpr (total_bound (n:=n) c pw hl q hψ)
  have hℓ := loss_nonneg (ψ:=ψ) (n:=n) c pw hl
  have h₁ := (le_add_of_nonneg_right (div_nonneg (mul_nonneg hw.le hℓ) (sq_nonneg 𝑽))).trans hh
  have h₂ := (le_add_of_nonneg_left
    (div_nonneg (mul_nonneg (div_nonneg hi.le (by norm_num)) hq) hv.le)).trans hh
  have h₃ := (div_le_iff₀ (pow_pos hv 2)).mp h₂
  obtain ⟨ha₁,ha₂⟩ := Hazel.loss_lower hw 𝔓 (aligned c pw hl n ψ)
  refine ⟨?_,h₃,?_,(mul_le_mul_of_nonneg_left ha₂ hw.le).trans h₃⟩
  · rw [le_div_iff₀ hi]
    linarith only [(div_le_iff₀ hv).mp h₁]
  have h₄ : 𝒘*(Hazel.gap 𝒘 𝔓 𝑼/2) ≤ 𝖊*𝑽^2 :=
    (mul_le_mul_of_nonneg_left ha₁ hw.le).trans h₃
  linarith only [h₄]

theorem replace (c : Choice s θ p) (hn : n ≤ 𝑱)
    (pg : Thicket.Grid θ (3*𝛂) n) (pw : Plateau.Window 𝒔 p 𝒆 𝒁)
    (ha : 0 ≤ a) (hy : ample a y) (hl : -log x ≤ y^2) (ho : log (1/𝒘) ≤ y^2/2+1)
    (q : Particles s N) (hψ : State .hard N ψ) (he : kinetic ψ ≤ x^4000*𝑽) (hD : 0 < D)
    (hcost : 𝑪 ≤ 𝒏^2*𝒘/D*𝑽) {σ : Site L → ℝ} (hσ : Sieve.Bounded σ) :
    deviation s θ p n ψ σ ≤ 2*10^15*𝒏*(8*𝖊*𝑽/𝑰₁) +
      96*𝒏*Olive.tail σ (lead s θ p n ψ) := by
  have hh := (saturation c hn pg pw ha hy hl ho q hψ he hD hcost).1
  have hd := s.density.pos
  exact (deviation_bound c pw hl q hψ hσ).trans
    (add_le_add (mul_le_mul_of_nonneg_left hh (by positivity)) le_rfl)

end Laurel
end Moat
