module

public import Moat.OnyxSeed
public import Moat.OnyxBound

/-! # Low radial support and a moving unlabelled trimer field on the actual grid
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


omit [NeZero L] in
theorem ratio (c : Choice s θ p) (ht : τ ≤ 1) : τ*𝒘/𝒗 ≤ 𝒆 := by
  rw [div_le_iff₀ c.span.pos]
  exact (mul_le_of_le_one_left s.width.pos.le ht).trans (s.width.le (s.tolerance.mul c.span))

theorem frame (c : Choice s θ p) : Pane.Frame 𝒗 𝒁₁ :=
  Pane.frame c.span.pos (c.span.le (s.unit.div (s.C 20))) (s.unit.le (c.span.mul s.box_bound))

theorem result (c : Choice s θ p) (hl : -log x ≤ y^2)
    (q : Particles s N) (hψ : State .hard N ψ) (ht : 0 < τ) (ht' : τ ≤ 1/10)
    (ht₀ : 𝒆 ≤ τ^2)
    (hv : deviation s θ p n ψ 𝛘 ≤ Jade.factor*τ^2*(𝒏*𝑽)) (o : Bool) :
    𝔻 o ≤ (2*Jade.factor+16*10^19)*τ^2*(𝒏*𝑽) ∧
    (∑ k, ‖fourier (𝒀 o) k‖^2 ≤ 4000000^2*(N:ℝ)) ∧
    ∀ k, fourier (𝒀 o) k ≠ 0 →
      height k ≤ 37*τ*𝒘 ∧ Shear.jac o k ≤ 3*θ := by
  have hw := s.width.pos
  have hn := s.density.pos
  have hV := volume_pos L
  have h₁ : τ ≤ 1 := by linarith only [ht']
  have h₂ : 𝒆 ≤ τ := ht₀.trans (by nlinarith only [ht,h₁])
  obtain ⟨hσ,_,hs⟩ := screen s h₂ h₁
  have hT := contract (n:=n) c hl
  refine ⟨?_,mass_bound s.stretch hψ hT hσ θ 𝒕 o,?_⟩
  · have hh := bound s.stretch hψ (Onyx.frame c) (Jade.admissible s h₂ h₁)
      (mul_pos ht hw) hT quiet 𝒏 θ 𝒕 𝔙 o
    have h₃ := mul_le_mul ((ratio c h₁).trans ht₀) q.above
      (Nat.cast_nonneg _) (sq_nonneg _)
    refine hh.trans ?_
    unfold deviation Jade.mask at hv
    linarith only [h₃,hv]
  intro k hk
  obtain ⟨h₃,h₄⟩ := geometry c.tilt.pos hs hk
  have h₅ := (s.cap.le (s.tolerance.mul s.width)).trans
    (mul_le_mul_of_nonneg_right h₂ hw.le)
  have h₆ : 36*𝒘 ≤ θ := ((s.C 36).mul s.width).le c.tilt
  exact ⟨by linarith only [h₃,h₅],
    by linarith only [h₄,h₆,mul_le_of_le_one_left hw.le h₁]⟩

end Onyx
end Moat
