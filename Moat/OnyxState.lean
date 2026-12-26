module

public import Moat.OnyxTotal
public import Moat.JadeBulk
public import Moat.OpalResult

/-! # Effective two-axis trimer data for canonical near minimizers
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Onyx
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
local notation "𝔘" => primary s θ p n
local notation "𝔙" => rear s θ p n
local notation "𝑼" => Stem.input 𝒓 𝔘 ψ
local notation "𝔓" => (profile L x y)
local notation "𝖊" => Laurel.error a D y
local notation "𝜇" => Tray.distribution (Cloud.part L 𝒖) 8
set_option exponentiation.threshold 6000
set_option maxHeartbeats 2400000

local notation "𝛘" => (mask L 𝒘 τ)
local notation "𝔗" => Olive.tail 𝛘 (lead s θ p n ψ)
local notation "𝑻" => Laurel.seed s θ p n
local notation "𝒀" => carrier 𝒓 θ 𝒕 𝛘 𝑻 ψ
local notation "𝒁₁" => pieces L 𝒗
local notation "𝔻" => err 𝒓 𝒏 θ 𝒕 𝒁₁ 𝛘 𝑻 𝔙 ψ

local notation "𝔅" => ((2*𝒏)^2*Relay.energy 𝒓 𝔙 ψ)
local notation "𝔐" => (∑ o, ∑ k, ‖fourier (𝒀 o) k‖^2)

open Moat.Truncated Moat.Dilute
variable {K : ℝ} {u : Repulsion}
local notation "𝓵" => 𝓝[>] (0:ℝ)
local notation "𝒶" => comparison u
local notation "𝑷" => parameter u

variable (s θ p n ψ τ) in
def Estimate : Prop :=
  |𝔐-𝒏*𝑽| ≤ tolerance*τ*(𝒏*𝑽) ∧
  (∑ o, 𝔻 o) ≤ 2*amount*τ^2*(𝒏*𝑽) ∧
  (∀ o k, fourier (𝒀 o) k ≠ 0 → height k ≤ 37*τ*𝒘 ∧ Shear.jac o k ≤ 3*θ) ∧
  (Opal.overlap 𝑼 ≤ 8*10^10*τ^10*𝑽) ∧
  (𝔗 ≤ 2*10^16*τ^4*𝑽) ∧
  (∀ o, Olive.tail 𝛘 (fun v => 𝑼 v o) ≤ 3*10^30*τ^2*𝑽)

theorem estimate (c : Choice s θ p) (hn : n ≤ 𝑱)
    (pg : Thicket.Grid θ (3*𝛂) n) (pw : Plateau.Window 𝒔 p 𝒆 𝒁)
    (hy : ample 𝒶 y) (hl : -log x ≤ y^2) (ho : log (1/𝒘) ≤ y^2/2+1)
    (hd : 𝑰₁/2 ≤ ceiling K y) (hu : 1+9*𝑷 ≤ 𝑰₁/2*y)
    (ht : 0 < τ) (ht' : τ ≤ 1/10^5) (ht₀ : 𝒆 ≤ (τ^2)^2)
    (hdef : Laurel.error 𝒶 (ceiling K y) y ≤ (τ^2)^6)
    (q : Particles s N) (hψ : State .hard N ψ)
    (hc : Truncated.cost 𝑷 ψ ≤ Jade.bound K x y*𝑽) :
    Estimate (s:=s) (θ:=θ) (p:=p) (n:=n) (ψ:=ψ) (τ:=τ) := by
  have hD := (half_pos Contour.phaseI_pos).trans_le hd
  have ha := (comparison_pos u).le
  have ht₁ : τ ≤ 1 := by linarith only [ht']
  rw [←pow_mul] at ht₀ hdef
  obtain ⟨he,hcost⟩ := protect s hd hu hc
  obtain ⟨h₁,h₂,h₃⟩ := Onyx.total c hn pg pw ha hy hl ho q hψ he hD hcost ht
    (by linarith only [ht']) (ht₀.trans (pow_le_pow_of_le_one ht.le ht₁ (by decide)))
    (hdef.trans (pow_le_pow_of_le_one ht.le ht₁ (by decide)))
  have hδ := hdef.trans (pow_le_pow_of_le_one ht.le ht₁ (by decide : 10 ≤ 2*6))
  obtain ⟨h₄,h₅,h₆⟩ := Opal.result c hn pg pw ha hy hl ho q hψ he hD hcost ht ht'
    (ht₀.trans (pow_le_pow_of_le_one ht.le ht₁ (by decide))) hδ
  exact ⟨h₁,h₂,h₃,h₄.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hδ (by positivity)) (volume_pos L).le),h₅,h₆⟩

end Onyx
end Moat
