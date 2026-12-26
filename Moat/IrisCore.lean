module

public import Moat.IrisNorm

/-! # Quantitative interior support on the actual grid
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


variable (s θ p n ψ τ) in
def field (o : Bool) :=
  Onyx.signal 𝒓 (cut (Facet.tips L x) (Axial.cap θ 𝒕 o)) 𝛘 𝑻 ψ

local notation "𝒈" => Iris.field (s:=s) (θ:=θ) (p:=p) (n:=n) (ψ:=ψ) (τ:=τ)
local notation "𝓜" => (∑ o, ∑ k, ‖fourier (𝒈 o) k‖^2)
local notation "𝓓" => (∑ o, ∑ k, ‖fourier (𝒀 o) k-fourier (𝒈 o) k‖^2)
local notation "𝓡" => (∑ o, Maple.residual 𝒁₁ (Onyx.line 𝒓 𝒏 𝔙 ψ o) (𝒈 o))

theorem support (c : Choice s θ p) (ht : 𝒆 ≤ τ) (ht' : τ ≤ 1)
    {o : Bool} {k : Site L} (hk : fourier (𝒈 o) k ≠ 0) :
    height k ≤ 37*τ*𝒘 ∧ jac o k ≤ θ/2 := by
  have hθ : 2*θ ≤ 1/4 := ((s.C 2).mul c.tilt).le (s.unit.div (s.C 4))
  have hc : 𝒕 ≤ 1/4 := s.cap.le (s.unit.div (s.C 4))
  have ha : 20*x^404 ≤ θ/4 := ((s.C 20).mul s.delta).le (c.tilt.div (s.C 4))
  have hb : 36*𝒘 ≤ θ/4 := ((s.C 36).mul s.width).le (c.tilt.div (s.C 4))
  obtain ⟨h₁,h₂⟩ := inside c.tilt.pos hθ hc s.delta.pos (s.subcore.le (s.delta.pow 2))
    (by linarith only [ha,c.tilt.pos]) (Jade.screen s ht ht').2.2 hk
  have h₃ := (s.cap.le (s.tolerance.mul s.width)).trans
    (mul_le_mul_of_nonneg_right ht s.width.pos.le)
  exact ⟨by linarith only [h₁,h₃],
    by linarith only [h₂,ha,hb,mul_le_of_le_one_left s.width.pos.le ht']⟩

theorem close (c : Choice s θ p) (hl : -log x ≤ y^2)
    (q : Particles s N) (hψ : State .hard N ψ) (he : kinetic ψ ≤ x^4000*𝑽)
    (ht : 0 < τ) (ht' : τ ≤ 1) (ht₀ : 𝒆 ≤ τ^2) :
    𝓓 ≤ 2*4000000^2*τ^2*(𝒏*𝑽) ∧
    𝔐 ≤ 4*4000000^2*(𝒏*𝑽) ∧ 𝓜 ≤ 4*4000000^2*(𝒏*𝑽) := by
  have hσ := (Jade.screen s (ht₀.trans (by nlinarith only [ht,ht'])) ht').1
  have hT := Onyx.contract (n:=n) c hl
  have hh := Facet.depleted hψ s.xpos s.tiny s.sub q.high_count he
  have hx : x^1601*𝑽 ≤ τ^2*(𝒏*𝑽) := by
    rw [show x^1601 = x*x^1600 by ring,mul_assoc]
    exact mul_le_mul_of_nonneg_right ((s.axis.le s.tolerance).trans ht₀) s.total.pos.le
  have h₁ (o) := left_mass s.stretch hT hσ (Axial.cap_unit θ 𝒕 o) (univ \ Facet.tips L x) ψ
  have h₂ (o) := Onyx.mass_bound s.stretch hψ hT hσ θ 𝒕 o
  have h₃ (o) := left_mass s.stretch hT hσ (Axial.cap_unit θ 𝒕 o) (Facet.tips L x) ψ
  have h₄ := occ_le hψ (Facet.tips L x)
  refine ⟨?_,?_,?_⟩
  · rw [Fintype.sum_bool]
    simp only [field,carrier,Iris.split]
    linarith only [h₁ true,h₁ false,hh,hx]
  · rw [Fintype.sum_bool]
    linarith only [h₂ true,h₂ false,q.high_count]
  rw [Fintype.sum_bool]
  unfold field
  linarith only [h₃ true,h₃ false,h₄,q.high_count]

end Iris
end Moat
