module

public import Moat.WrenResult

/-! # One field for all momenta in a fixed compact set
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

open Moat.Truncated Moat.Dilute
variable {K ε : ℝ} {u : Repulsion}
local notation "𝓵" => 𝓝[>] (0:ℝ)
local notation "𝒶" => comparison u
local notation "𝑷" => parameter u

variable (s θ p n ψ τ C ε) in
def accurate : Prop :=
  |𝓜-𝒏*𝑽| ≤ ε*(𝒏*𝑽) ∧
  (∀ o k, fourier (𝒈 o) k ≠ 0 → height k ≤ ε*𝒘 ∧ jac o k ≤ θ/2) ∧
  (∀ v, Fiber.Far (1/C) C 𝒘 v → 𝒟 v ≤ ε*(𝒏*𝑽))

omit [NeZero L] in
theorem compact (s : Base L x y) (θ p : ℝ) (hc : 0 < C) (hy : C ≤ y)
    (hv : Fiber.Far (1/C) C 𝒘 v) :
    Outer (sizes L x y θ p) v ∧ ∀ o, 1 ≤ C*jac o v := by
  have h₁ : 8*𝛂 ≤ 1/y := ((s.C 8).mul s.cross).le (s.unit.div s.log_base)
  have h₂ : y ≤ 𝒃/4 := s.log_base.le (s.extent.div (s.C 4))
  have h₃ := one_div_le_one_div_of_le hc hy
  refine ⟨⟨fun o => (h₁.trans h₃).trans (hv.1 o),
    hv.2.trans (mul_le_mul_of_nonneg_right (hy.trans h₂) s.width.pos.le)⟩,fun o => ?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ hc).mp (hv.1 o)

theorem accurate_of (c : Choice s θ p) (hl : -log x ≤ y^2)
    (pw : Plateau.Window 𝒔 p 𝒆 𝒁) (hy : ample 𝒶 y)
    (q : Particles s N) (hψ : State .hard N ψ)
    (hd : 𝑰₁/2 ≤ ceiling K y) (hu : 1+9*𝑷 ≤ 𝑰₁/2*y)
    (hc : Truncated.cost 𝑷 ψ ≤ Jade.bound K x y*𝑽)
    (ht : 0 < τ) (ht' : τ ≤ 1/10^5) (ht₀ : 𝒆 ≤ τ^2)
    (h : 𝓞) (hC : 0 < C) (hC' : C ≤ y)
    (h₁ : 37*τ ≤ ε) (h₂ : (Onyx.tolerance+10^15)*τ ≤ ε)
    (h₃ : Wren.factor C*τ^2 ≤ ε) :
    accurate (s:=s) (θ:=θ) (p:=p) (n:=n) (ψ:=ψ) (τ:=τ) (C:=C) (ε:=ε) := by
  have he := (Jade.protect s hd hu hc).1
  have hn := s.total.pos.le
  obtain ⟨hm,_,hj,_⟩ := Iris.result c hl q hψ he ht (by linarith only [ht']) ht₀ h
  refine ⟨hm.trans (mul_le_mul_of_nonneg_right h₂ hn),?_,?_⟩
  · intro o k hk
    exact ⟨(hj o k hk).1.trans (mul_le_mul_of_nonneg_right h₁ s.width.pos.le),(hj o k hk).2⟩
  intro v hv
  obtain ⟨hao,hj⟩ := compact s θ p hC hC' hv
  exact (Wren.result c hl pw hy q hψ he ht (by linarith only [ht']) ht₀ h hao hC hj).trans
    (mul_le_mul_of_nonneg_right h₃ hn)

theorem choose (C : ℝ) (he : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1/10^5 ∧ 37*τ ≤ ε ∧ (Onyx.tolerance+10^15)*τ ≤ ε ∧
      Wren.factor C*τ^2 ≤ ε := by
  have h : Tendsto (fun t : ℝ => t) 𝓵 (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hm (c : ℝ) : Tendsto (fun t : ℝ => c*t) 𝓵 (𝓝 0) := by
    simpa only [mul_zero] using h.const_mul c
  have hd : Tendsto (fun t : ℝ => Wren.factor C*t^2) 𝓵 (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero] using (h.pow 2).const_mul (Wren.factor C)
  apply Eventually.exists (f:=𝓵)
  filter_upwards [self_mem_nhdsWithin, h.eventually_le_const (by norm_num : (0:ℝ) < 1/10^5),
    (hm 37).eventually_le_const he,(hm (Onyx.tolerance+10^15)).eventually_le_const he,hd.eventually_le_const he]
    with t ht h₀ h₁ h₂ h₃
  exact ⟨ht,h₀,h₁,h₂,h₃⟩

end Wren
end Moat
