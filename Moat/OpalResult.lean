module

public import Moat.JadeResult
public import Moat.OpalTail
public import Moat.OpalScalar

/-! # Quantitative separation and slow variation of the two orientations
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Opal
open Moat.Ruler Moat.Chords Moat.Cloud Moat.Aperture Moat.Laurel Moat.Spectral Moat.Jade
variable {L N : ℕ} [NeZero L] {x y θ p τ δ η a D : ℝ}
    {n : ℕ} {ψ : Wave (Site L)} {s : Base L x y}
local notation "𝒔" => (x^800*y^(1000000000:ℤ))
local notation "𝒗" => (p+16*𝒔)
local notation "𝑽" => volume L
local notation "𝒁" => pieces L 𝒔
local notation "𝒆" => (y^(-8:ℤ))
local notation "𝒘" => (x^800/y)
local notation "𝛂" => (y^(-100000:ℤ))
local notation "𝒖" => (x^800*y^(-2500000000:ℤ))
local notation "𝒃" => (y^(10000000:ℤ))
local notation "𝒕" => (x^1200*y^(400:ℤ))
local notation "𝒏" => x^1600
local notation "𝑱" => ⌈y^4⌉₊
local notation "𝒓" => (1+𝒆)
local notation "𝑰₁" => Contour.phaseI
local notation "𝑪" => Truncated.cost a ψ
local notation "𝔘" => Laurel.primary s θ p n
local notation "𝔙" => rear s θ p n
local notation "𝑼" => Stem.input 𝒓 𝔘 ψ
local notation "𝔓" => (profile L x y)
local notation "𝖊" => Laurel.error a D y
local notation "𝜇" => Tray.distribution (Cloud.part L 𝒖) 8
set_option exponentiation.threshold 6000
set_option maxHeartbeats 800000

local notation "𝛘" => (mask L 𝒘 τ)
local notation "𝔗" => Olive.tail 𝛘 (lead s θ p n ψ)
local notation "𝑮" => Hazel.gap 𝒘 𝔓 𝑼
local notation "𝑹" => (∑ v, Hazel.axis 𝔓 (𝑼 v))

theorem result (c : Choice s θ p) (hn : n ≤ 𝑱)
    (pg : Thicket.Grid θ (3*𝛂) n) (pw : Plateau.Window 𝒔 p 𝒆 𝒁)
    (ha : 0 ≤ a) (hy : ample a y) (hl : -log x ≤ y^2) (ho : log (1/𝒘) ≤ y^2/2+1)
    (q : Particles s N) (hψ : State .hard N ψ) (he : kinetic ψ ≤ x^4000*𝑽) (hD : 0 < D)
    (hcost : 𝑪 ≤ 𝒏^2*𝒘/D*𝑽)
    (ht : 0 < τ) (ht' : τ ≤ 1/10^5) (ht₀ : 𝒆 ≤ τ^3) (hdef : 𝖊 ≤ τ^10) :
    overlap 𝑼 ≤ 8*10^10*𝖊*𝑽 ∧
    𝔗 ≤ 2*10^16*τ^4*𝑽 ∧
    ∀ o, Olive.tail 𝛘 (fun v => 𝑼 v o) ≤ 3*10^30*τ^2*𝑽 := by
  have hv := volume_pos L
  have ht₁ : τ ≤ 1 := by linarith only [ht']
  have ht₂ : τ^2 ≤ 1/10^10 := by nlinarith only [ht,ht']
  have ht₃ : τ^3 ≤ τ^2 := pow_le_pow_of_le_one ht.le ht₁ (by decide)
  have ht₄ : τ^3 ≤ τ := by nlinarith only [ht₃,ht,ht₁]
  have ht₅ : 10^10*τ^3 ≤ τ := by linarith only [mul_le_mul_of_nonneg_right ht₂ ht.le]
  obtain ⟨hm,hcore,_⟩ := screen s (ht₀.trans ht₄) ht₁
  have z := zone s ht₀ (by linarith only [ht₃,ht₂])
  have hμ := clouded s ht₀
  have hs := s.mesh.le (s.width.div (s.C 4))
  have ha₁ := aligned c pw hl n ψ
  have hq : Ray.quota 𝒓 𝔘 ψ ≤ 𝑽 := by
    linarith only [(caps (n:=n) c pw hl q hψ).1,
      mul_le_mul_of_nonneg_right s.eps_le hv.le,hv]
  obtain ⟨_,_,hg,hx⟩ := saturation c hn pg pw ha hy hl ho q hψ he hD hcost
  have h₁ : 𝔗 ≤ 2*10^16*τ^4*𝑽 := together_tail ht ht₁ hv
    (Coral.result z hμ hs ht ht₁ hm.unit hcore ha₁) hg hq hdef
  refine ⟨?_,h₁,fun o => individual ht ht₁ hv
    (tails z hμ hs ht ht₁ ht₅ hm.unit hcore 𝑼 o) hg h₁ hdef⟩
  have hh : 𝑽*overlap 𝑼 ≤ (8*10^10)*𝒘*𝑹 := mixed z hμ hs (ht₃.trans ht₂) ha₁
  apply le_of_mul_le_mul_left _ hv
  linarith only [hh,hx]

end Opal
end Moat
