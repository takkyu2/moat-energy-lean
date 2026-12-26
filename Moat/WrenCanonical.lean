module

public import Moat.WrenCompact

/-! # Uniform trimer source replacement along all canonical sequences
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

def resolved (u : Repulsion) (N : ℕ) (K τ C ε : ℝ) (s : Base L x y) : Prop :=
  ∃ n ≤ 𝑱, ∃ θ p : ℝ, Choice s θ p ∧ Thicket.Grid θ (3*𝛂) n ∧
    Plateau.Window 𝒔 p 𝒆 𝒁 ∧
    (∀ M (φ : Wave (Site L)), State .hard M φ → Particles s M →
      Truncated.cost (parameter u) φ ≤ Jade.bound K x y*𝑽 → accurate (C:=C) (ε:=ε) (s:=s) (θ:=θ) (p:=p) (n:=n) (ψ:=φ) (τ:=τ)) ∧
    ∀ ψ : Wave (Site L), State u N ψ → form u ψ ≤ Jade.bound K x y*𝑽 →
      ∃ M ≤ N, ∃ φ : Wave (Site L), State .hard M φ ∧ Particles s M ∧
        Truncated.cost (parameter u) φ ≤ form u ψ ∧ (u = .hard → M = N ∧ φ = ψ) ∧
        accurate (C:=C) (ε:=ε) (s:=s) (θ:=θ) (p:=p) (n:=n) (ψ:=φ) (τ:=τ)

theorem canonical (u : Repulsion) (hk : constantTerm u < K)
    (hC : 0 < C) (he : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1/10^5 ∧
    ∀ᶠ ρ in 𝓵, ∀ R M : ℕ → ℕ, Tendsto R atTop atTop →
    Tendsto (fun j => density (R j) (M j)) atTop (𝓝 ρ) →
    ∀ᶠ j in atTop, 0 < R j ∧ M j ≤ (R j)^2 ∧
      box u (R j) (M j) < Jade.bound K (Canopy.X ρ) (Canopy.Y ρ) ∧
      ∀ [NeZero (R j)], ∃ s : Base (R j) (Canopy.X ρ) (Canopy.Y ρ),
        resolved u (M j) K τ C ε s := by
  obtain ⟨τ,ht,ht',h₁,h₂,h₃⟩ := Wren.choose C he
  refine ⟨τ,ht,ht',?_⟩
  filter_upwards [Dilute.small,Onyx.canonical u hk ht ht',
    Canopy.infinity.eventually (Jade.data u K ht),Canopy.infinity.eventually (eventually_ge_atTop C)]
    with ρ hρ hc h hC'
  obtain ⟨hlarge,hy,hd,_,hu,ht₀,_⟩ := h
  have hx := Canopy.positive ρ
  have hh := Canopy.root hρ.1
  have hsq : (Canopy.Y ρ)^2 = twiceLog ((Canopy.X ρ)^1600) := by
    rw [hh];exact sq_sqrt (twice_pos hρ.2.2).le
  have hl : 1 < ell ((Canopy.X ρ)^1600) := by rw [hh];exact hρ.2.2
  have hx' := (separated hx hlarge hl hsq).2
  intro R M hr hm
  filter_upwards [hc R M hr hm] with j hj
  refine ⟨hj.1,hj.2.1,hj.2.2.1,?_⟩
  intro hL
  obtain ⟨s,n,hn,θ,p,c,pg,pw,hu₀,hb⟩ := hj.2.2.2
  refine ⟨s,n,hn,θ,p,c,pg,pw,?_,?_⟩
  · intro m φ hφ q hc
    exact accurate_of c hx' pw hy q hφ hd hu hc ht ht' ht₀ (hu₀ m φ hφ q hc) hC hC' h₁ h₂ h₃
  intro ψ hψ hc
  obtain ⟨m,hM,φ,hφ,q,hc₀,h₄,h₅⟩ := hb ψ hψ hc
  exact ⟨m,hM,φ,hφ,q,hc₀,h₄,accurate_of c hx' pw hy q hφ hd hu (hc₀.trans hc)
    ht ht' ht₀ h₅ hC hC' h₁ h₂ h₃⟩

end Wren
end Moat
