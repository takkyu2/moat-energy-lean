module

public import Moat.JadeScales
public import Moat.JadeScalar

/-! # A moving low-frequency trimer seed at the actual lower-bound scales
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Jade
open Moat.Ruler Moat.Chords Moat.Cloud Moat.Aperture Moat.Laurel Moat.Spectral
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
local notation "𝔘" => primary s θ p n
local notation "𝔙" => rear s θ p n
local notation "𝑼" => Stem.input 𝒓 𝔘 ψ
local notation "𝔓" => (profile L x y)
local notation "𝖊" => Laurel.error a D y
local notation "𝜇" => Tray.distribution (Cloud.part L 𝒖) 8
set_option exponentiation.threshold 6000
set_option maxHeartbeats 800000

local notation "𝛘" => (mask L 𝒘 τ)
local notation "𝔗" => Olive.tail 𝛘 (lead s θ p n ψ)

theorem tail (c : Choice s θ p) (hn : n ≤ 𝑱)
    (pg : Thicket.Grid θ (3*𝛂) n) (pw : Plateau.Window 𝒔 p 𝒆 𝒁)
    (ha : 0 ≤ a) (hy : ample a y) (hl : -log x ≤ y^2) (ho : log (1/𝒘) ≤ y^2/2+1)
    (q : Particles s N) (hψ : State .hard N ψ) (he : kinetic ψ ≤ x^4000*𝑽) (hD : 0 < D)
    (hcost : 𝑪 ≤ 𝒏^2*𝒘/D*𝑽)
    (ht : 0 < τ) (ht' : τ ≤ 1/10) (ht₀ : 𝒆 ≤ τ^2) (hdef : 𝖊 ≤ τ^6) :
    𝔗 ≤ 2*10^16*τ^2*𝑽 := by
  have hv := volume_pos L
  obtain ⟨hm,hcore,_⟩ := screen s (show 𝒆 ≤ τ by nlinarith only [ht,ht',ht₀])
    (by linarith only [ht'])
  have hq : Ray.quota 𝒓 𝔘 ψ ≤ 𝑽 := by
    linarith only [(caps (n:=n) c pw hl q hψ).1,
      mul_le_mul_of_nonneg_right s.eps_le hv.le,hv]
  have hh := Coral.result (zone s ht₀ (by nlinarith only [ht,ht'])) (clouded s ht₀)
    (s.mesh.le (s.width.div (s.C 4))) ht (by linarith only [ht']) hm.unit hcore
    (aligned c pw hl n ψ)
  have hg := (saturation c hn pg pw ha hy hl ho q hψ he hD hcost).2.2.1
  exact control ht hv hh hg hq hdef

theorem result (c : Choice s θ p) (hn : n ≤ 𝑱)
    (pg : Thicket.Grid θ (3*𝛂) n) (pw : Plateau.Window 𝒔 p 𝒆 𝒁)
    (ha : 0 ≤ a) (hy : ample a y) (hl : -log x ≤ y^2) (ho : log (1/𝒘) ≤ y^2/2+1)
    (q : Particles s N) (hψ : State .hard N ψ) (he : kinetic ψ ≤ x^4000*𝑽) (hD : 0 < D)
    (hcost : 𝑪 ≤ 𝒏^2*𝒘/D*𝑽)
    (ht : 0 < τ) (ht' : τ ≤ 1/10) (ht₀ : 𝒆 ≤ τ^2) (hdef : 𝖊 ≤ τ^6) :
    Sieve.Bounded 𝛘 ∧
    (∀ P, 18*(τ*𝒘) < gap P 0 → 𝛘 P = 0) ∧
    𝔗 ≤ 2*10^16*τ^2*𝑽 ∧
    deviation s θ p n ψ 𝛘 ≤ factor*τ^2*(𝒏*𝑽) := by
  have ht₁ : τ ≤ 1 := by linarith only [ht']
  obtain ⟨hm,_,hs⟩ := screen s (show 𝒆 ≤ τ by nlinarith only [ht,ht',ht₀]) ht₁
  have hh := tail c hn pg pw ha hy hl ho q hψ he hD hcost ht ht' ht₀ hdef
  exact ⟨hm,hs,hh,shrink ht ht₁ (volume_pos L) s.density.pos
    (Laurel.replace c hn pg pw ha hy hl ho q hψ he hD hcost hm) hh hdef⟩

end Jade
end Moat
