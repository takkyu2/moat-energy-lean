module

public import Moat.IrisCore

/-! # Interior trimer vector and angular synthesis on every occupied box
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Iris
open Moat.Ruler Moat.Chords Moat.Cloud Moat.Aperture Moat.Laurel Moat.Spectral Moat.Jade Moat.Onyx Moat.Shear Moat.EdgeMask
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

local notation "𝛘" => (Jade.mask L 𝒘 τ)
local notation "𝔗" => Olive.tail 𝛘 (lead s θ p n ψ)
local notation "𝑻" => Laurel.seed s θ p n
local notation "𝒀" => carrier 𝒓 θ 𝒕 𝛘 𝑻 ψ
local notation "𝒁₁" => pieces L 𝒗
local notation "𝔻" => err 𝒓 𝒏 θ 𝒕 𝒁₁ 𝛘 𝑻 𝔙 ψ

local notation "𝔅" => ((2*𝒏)^2*Relay.energy 𝒓 𝔙 ψ)
local notation "𝔐" => (∑ o, ∑ k, ‖fourier (𝒀 o) k‖^2)

local notation "𝒈" => Iris.field (s:=s) (θ:=θ) (p:=p) (n:=n) (ψ:=ψ) (τ:=τ)
local notation "𝓜" => (∑ o, ∑ k, ‖fourier (𝒈 o) k‖^2)
local notation "𝓓" => (∑ o, ∑ k, ‖fourier (𝒀 o) k-fourier (𝒈 o) k‖^2)
local notation "𝓡" => (∑ o, Maple.residual 𝒁₁ (Onyx.line 𝒓 𝒏 𝔙 ψ o) (𝒈 o))

def error := 4*Onyx.amount+4*4000000^2

theorem result (c : Choice s θ p) (hl : -log x ≤ y^2)
    (q : Particles s N) (hψ : State .hard N ψ) (he : kinetic ψ ≤ x^4000*𝑽)
    (ht : 0 < τ) (ht' : τ ≤ 1) (ht₀ : 𝒆 ≤ τ^2)
    (h : Onyx.Estimate (s:=s) (θ:=θ) (p:=p) (n:=n) (ψ:=ψ) (τ:=τ)) :
    |𝓜-𝒏*𝑽| ≤ (Onyx.tolerance+10^15)*τ*(𝒏*𝑽) ∧
    𝓡 ≤ Iris.error*τ^2*(𝒏*𝑽) ∧
    (∀ o k, fourier (𝒈 o) k ≠ 0 → height k ≤ 37*τ*𝒘 ∧ jac o k ≤ θ/2) ∧
    𝓜 ≤ 4*4000000^2*(𝒏*𝑽) := by
  obtain ⟨hd,hu,hv⟩ := close (n:=n) c hl q hψ he ht ht' ht₀
  refine ⟨Iris.compare ht s.total.pos h.1 hu hv (Iris.total ht 𝒀 𝒈) hd,?_,
    fun _ _ => support c (ht₀.trans (by nlinarith only [ht,ht'])) ht',hv⟩
  have hh := sum_le_sum (s:=univ) fun o _ => cost (Onyx.frame c)
    (Onyx.line 𝒓 𝒏 𝔙 ψ o) (𝒀 o) (𝒈 o)
  rw [←mul_sum,sum_add_distrib] at hh
  have hr := h.2.1
  unfold err at hr
  unfold Iris.error
  linarith only [hh,hr,hd]

end Iris
end Moat
