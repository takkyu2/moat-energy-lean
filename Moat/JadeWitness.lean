module

public import Moat.JadeCeiling

/-! # Particle number and cost for all states under the additive ceiling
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

theorem compress (s : Base L x y)
    (hy : ample 𝒶 y) (hd : 𝑰₁/2 ≤ ceiling K y) (hμ : 1/y ≤ 𝝁)
    (h₁ : (1-𝒆/2)*𝒏 ≤ density L N) (h₂ : density L N ≤ (1+𝒆)*𝒏)
    (hψ : State u N ψ) (he : form u ψ ≤ bound K x y*𝑽) :
    ∃ M ≤ N, ∃ φ : Wave (Site L), State .hard M φ ∧ Particles s M ∧
       Truncated.cost 𝑷 φ ≤ form u ψ ∧ (u = .hard → M = N ∧ φ = ψ) := by
  have hv := volume_pos L
  have hp : ∀ M, (1-𝒆)*𝒏 ≤ density L M → density L M ≤ density L N → Particles s M := by
    intro M hl hu
    have hh := hu.trans h₂
    rw [density,le_div_iff₀ hv] at hl
    rw [density,div_le_iff₀ hv] at hh
    rw [mul_assoc] at hl hh
    exact ⟨hl,hh⟩
  by_cases hu : u = .hard
  · subst u
    refine ⟨N,le_rfl,ψ,hψ,hp N ?_ le_rfl,?_,fun _ => ⟨rfl,rfl⟩⟩
    · exact (mul_le_mul_of_nonneg_right (by linarith only [s.eps] : 1-𝒆 ≤ 1-𝒆/2)
        s.density.pos.le).trans h₁
    exact (Truncated.below (parameter_nonneg _) _).trans_eq (hψ.fits.form _).symm
  have ht := price s hy hd hμ
  rw [show 𝒆/2*𝒏 = (1-𝒆/2)*𝒏-(1-𝒆)*𝒏 by ring] at ht
  obtain ⟨M,hM,φ,hφ,hl,hN,hc,_⟩ := Truncated.tight hψ h₁ ht he
  exact ⟨M,hM,φ,hφ,hp M hl hN,hc,fun hh => (hu hh).elim⟩

theorem protect (s : Base L x y) (hd : 𝑰₁/2 ≤ ceiling K y)
    (hu : 1+9*𝑷 ≤ 𝑰₁/2*y)
    (hc : Truncated.cost 𝑷 ψ ≤ bound K x y*𝑽) :
    kinetic ψ ≤ x^4000*𝑽 ∧ Truncated.cost 𝒶 ψ ≤ 𝒏^2*𝒘/ceiling K y*𝑽 := by
  have hp := parameter_nonneg u
  have h₁ := mul_le_mul_of_nonneg_right (high s hd hu) (volume_pos L).le
  rw [mul_assoc] at h₁
  exact ⟨(Truncated.above hp ψ).trans
    ((mul_le_mul_of_nonneg_left hc (by positivity)).trans h₁),(compare_cost u ψ).trans hc⟩

end Jade
end Moat
