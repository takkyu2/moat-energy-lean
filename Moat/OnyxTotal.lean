module

public import Moat.OnyxNorm
public import Moat.OnyxBudget

/-! # Both components together have the physical particle density to vanishing error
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
set_option maxHeartbeats 800000

local notation "𝛘" => (mask L 𝒘 τ)
local notation "𝔗" => Olive.tail 𝛘 (lead s θ p n ψ)
local notation "𝑻" => Laurel.seed s θ p n
local notation "𝒀" => carrier 𝒓 θ 𝒕 𝛘 𝑻 ψ
local notation "𝒁₁" => pieces L 𝒗
local notation "𝔻" => err 𝒓 𝒏 θ 𝒕 𝒁₁ 𝛘 𝑻 𝔙 ψ

local notation "𝔅" => ((2*𝒏)^2*Relay.energy 𝒓 𝔙 ψ)
local notation "𝔐" => (∑ o, ∑ k, ‖fourier (𝒀 o) k‖^2)

theorem total_move (c : Choice s θ p) (ht : 0 < τ) :
    |𝔅-𝔐| ≤ τ*(𝔅+𝔐)+1/τ*(∑ o, 𝔻 o) := by
  have hh := sum_le_sum (s:=univ) fun o _ =>
    mass_move ht (Onyx.frame c) (line 𝒓 𝒏 𝔙 ψ o) (𝒀 o)
  simp only [sum_add_distrib,←mul_sum,line_sum] at hh
  apply le_trans _ hh
  rw [←line_sum,←sum_sub_distrib]
  exact abs_sum_le_sum_abs ..

theorem total (c : Choice s θ p) (hn : n ≤ 𝑱)
    (pg : Thicket.Grid θ (3*𝛂) n) (pw : Plateau.Window 𝒔 p 𝒆 𝒁)
    (ha : 0 ≤ a) (hy : ample a y) (hl : -log x ≤ y^2) (ho : log (1/𝒘) ≤ y^2/2+1)
    (q : Particles s N) (hψ : State .hard N ψ) (he : kinetic ψ ≤ x^4000*𝑽) (hD : 0 < D)
    (hcost : 𝑪 ≤ 𝒏^2*𝒘/D*𝑽)
    (ht : 0 < τ) (ht' : τ ≤ 1/10) (ht₀ : 𝒆 ≤ τ^2) (hdef : 𝖊 ≤ τ^6) :
    |𝔐-𝒏*𝑽| ≤ tolerance*τ*(𝒏*𝑽) ∧
    (∑ o, 𝔻 o) ≤ 2*amount*τ^2*(𝒏*𝑽) ∧
    ∀ o k, fourier (𝒀 o) k ≠ 0 →
      height k ≤ 37*τ*𝒘 ∧ Shear.jac o k ≤ 3*θ := by
  have hv := volume_pos L
  have ht₁ : τ ≤ 1 := by linarith only [ht']
  have ht₂ : τ^2 ≤ τ := by nlinarith only [ht,ht₁]
  have h₁ := (Jade.result c hn pg pw ha hy hl ho q hψ he hD hcost ht ht' ht₀ hdef).2.2.2
  have h₂ := Onyx.result c hl q hψ ht ht' ht₀ h₁
  have h₃ : (∑ o, 𝔻 o) ≤ 2*amount*τ^2*(𝒏*𝑽) := by
    rw [Fintype.sum_bool,amount]
    linarith only [(h₂ true).1,(h₂ false).1]
  refine ⟨?_,h₃,fun o => (h₂ o).2.2⟩
  have h₄ : 𝔐 ≤ 4*4000000^2*(𝒏*𝑽) := by
    rw [Fintype.sum_bool]
    linarith only [(h₂ true).2.1,(h₂ false).2.1,q.above]
  obtain ⟨hq,hr⟩ := caps (n:=n) c pw hl q hψ
  have hh := (saturation c hn pg pw ha hy hl ho q hψ he hD hcost).1
  have ha₁ := budget s.density.pos hv ht (ht₀.trans ht₂) s.eps_le
    (hdef.trans (pow_le_of_le_one ht.le ht₁ (by decide))) hq hr hh s.eps.le
  exact normalize ht (mul_pos s.density.pos hv) ha₁.1 ha₁.2 h₄ (total_move c ht) h₃

end Onyx
end Moat
