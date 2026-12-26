module

public import Moat.WrenRate

/-! # The physical trimer source on transverse compact sets
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Wren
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

variable {C : ℝ} {v : Site L}
local notation "𝒛" => sizes L x y θ p
local notation "𝑴" => weights (pieces L 𝒗) (pieces L (𝒔/16)) (pieces L 𝒔) 𝒛
local notation "𝒟" => Lagoon.bill 𝒓 𝒏 𝑴 𝔙 ψ (target 𝒘) 𝒈
local notation "𝓞" => Onyx.Estimate (s:=s) (θ:=θ) (p:=p) (n:=n) (ψ:=ψ) (τ:=τ)
local notation "𝛈" => y^(-50000000:ℤ)

def factor (C : ℝ) := 2048*C*Iris.error+64*4000000^2

theorem result (c : Choice s θ p) (hl : -log x ≤ y^2)
    (pw : Plateau.Window 𝒔 p 𝒆 𝒁) (hy : ample a y)
    (q : Particles s N) (hψ : State .hard N ψ) (he : kinetic ψ ≤ x^4000*𝑽)
    (ht : 0 < τ) (ht' : 37*τ ≤ 1) (ht₀ : 𝒆 ≤ τ^2)
    (h : 𝓞)
    (hv : Outer 𝒛 v) (hc : 0 < C) (hj : ∀ o, 1 ≤ C*jac o v) :
    𝒟 v ≤ Wren.factor C*τ^2*(𝒏*𝑽) := by
  have ht₁ : τ ≤ 1 := by linarith only [ht']
  have ht₂ : 𝒆 ≤ τ := ht₀.trans (by nlinarith only [ht,ht₁])
  obtain ⟨_,h₁,h₂,h₃⟩ := Iris.result c hl q hψ he ht ht₁ ht₀ h
  have hv₁ := scalar c hl pw hy hv ht₂ ht' h₂
  have hb := Lagoon.replacement (front_sq c hl pw) (back_sq c hl pw hv hc hj) hv₁ h₁ h₃
  exact hb.trans_eq (by unfold Wren.factor;ring)

theorem mass (c : Choice s θ p) (hl : -log x ≤ y^2)
    (pw : Plateau.Window 𝒔 p 𝒆 𝒁) (hy : ample a y)
    (q : Particles s N) (hψ : State .hard N ψ) (he : kinetic ψ ≤ x^4000*𝑽)
    (ht : 0 < τ) (ht' : 37*τ ≤ 1) (ht₀ : 𝒆 ≤ τ^2)
    (h : 𝓞)
    (hc : 0 < C) (S : Finset (Site L))
    (hv : ∀ v ∈ S, Outer 𝒛 v ∧ ∀ o, 1 ≤ C*jac o v) :
    ∑ v ∈ S, 𝒟 v ≤ S.card*(Wren.factor C*τ^2*(𝒏*𝑽)) := by
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun v hS => Wren.result c hl pw hy q hψ he ht ht' ht₀ h
    (hv v hS).1 hc (hv v hS).2

end Wren
end Moat
