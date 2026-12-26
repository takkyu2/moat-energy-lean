module

public import Moat.JadeWitness

/-! # A single dilute grid works for every near minimizer in a fixed sector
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

open Moat.Dilute Moat.Truncated
variable {ρ K : ℝ} {u : Repulsion}
local notation "𝓵" => 𝓝[>] (0:ℝ)
local notation "𝑷" => parameter u
local notation "𝝁" => lossPrice u
local notation "𝒶" => comparison u

def settled (u : Repulsion) (N : ℕ) (K τ : ℝ) (s : Base L x y) : Prop :=
  ∃ n ≤ 𝑱, ∃ θ p : ℝ, Choice s θ p ∧ Thicket.Grid θ (3*𝛂) n ∧
    Plateau.Window 𝒔 p 𝒆 𝒁 ∧ Sieve.Bounded (mask L 𝒘 τ) ∧
    (∀ P, 18*(τ*𝒘) < gap P 0 → mask L 𝒘 τ P = 0) ∧
    (∀ M (φ : Wave (Site L)), State .hard M φ → Particles s M →
      Truncated.cost (parameter u) φ ≤ bound K x y*𝑽 →
      Olive.tail (mask L 𝒘 τ) (lead s θ p n φ) ≤ 2*10^16*τ^2*𝑽 ∧
      deviation s θ p n φ (mask L 𝒘 τ) ≤ factor*τ^2*(𝒏*𝑽)) ∧
    ∀ ψ : Wave (Site L), State u N ψ → form u ψ ≤ bound K x y*𝑽 →
      ∃ M ≤ N, ∃ φ : Wave (Site L), State .hard M φ ∧ Particles s M ∧
        Truncated.cost (parameter u) φ ≤ form u ψ ∧ (u = .hard → M = N ∧ φ = ψ)

theorem settle (s : Base L x y) (hy : ample 𝒶 y)
    (hd : 𝑰₁/2 ≤ ceiling K y) (hμ : 1/y ≤ 𝝁) (hu : 1+9*𝑷 ≤ 𝑰₁/2*y)
    (hl : -log x ≤ y^2) (ho : log (1/𝒘) ≤ y^2/2+1)
    (ht : 0 < τ) (ht' : τ ≤ 1/10) (ht₀ : 𝒆 ≤ τ^2)
    (hdef : Laurel.error 𝒶 (ceiling K y) y ≤ τ^6)
    (h₁ : (1-𝒆/2)*𝒏 ≤ density L N) (h₂ : density L N ≤ (1+𝒆)*𝒏) :
    settled u N K τ s := by
  obtain ⟨n,hn,θ,p,c,pg,pw⟩ := s.select hl
  obtain ⟨hm,_,hs⟩ := screen s (show 𝒆 ≤ τ by nlinarith only [ht,ht',ht₀])
    (by linarith only [ht'])
  refine ⟨n,hn,θ,p,c,pg,pw,hm,hs,?_,fun ψ hψ => compress s hy hd hμ h₁ h₂ hψ⟩
  intro M φ hφ q hcost
  obtain ⟨he,hc⟩ := protect s hd hu hcost
  exact (result c hn pg pw (comparison_pos u).le hy hl ho q hφ he
    ((half_pos Contour.phaseI_pos).trans_le hd) hc ht ht' ht₀ hdef).2.2

end Jade
end Moat
