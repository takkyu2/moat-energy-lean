module

public import Moat.NettleSelect
public import Moat.JadeWitness

/-! # Simultaneous density and exceptional set control after clipping
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Fig
open Moat.Ruler Moat.Truncated Moat.Dilute
variable {L N : ℕ} [NeZero L] {x y b μ ρ K : ℝ} {u : Repulsion} {ψ : Wave (Site L)}
local notation "𝑽" => volume L
local notation "𝒏" => (x^1600)
local notation "𝒆" => (y^(-8:ℤ))
local notation "𝑰₁" => Contour.phaseI
local notation "𝑷" => parameter u
local notation "𝒶" => comparison u
local notation "𝓵" => 𝓝[>] (0:ℝ)
set_option exponentiation.threshold 6000
set_option maxHeartbeats 1200000

omit [NeZero L] in
theorem short (s : Base L x y) (hy : ample 𝒶 y) (hd : 𝑰₁/2 ≤ Jade.ceiling K y)
    (hμ : 1/y ≤ μ) : Jade.bound K x y ≤ μ*(𝒆/2*𝒏) ∧ Jade.bound K x y ≤ μ*x^3900 := by
  have h (t : ℝ) (ht : 0 < t)
      (h₀ : 𝒏^2*(x^800/y) ≤ (1/y*t)*(𝑰₁/2)) : Jade.bound K x y ≤ μ*t := by
    have hi := half_pos Contour.phaseI_pos
    rw [Jade.bound,div_le_iff₀ (hi.trans_le hd)]
    have hl := mul_le_mul_of_nonneg_right hμ ht.le
    exact h₀.trans (mul_le_mul hl hd hi.le
      ((mul_pos (div_pos one_pos s.pos) ht).le.trans hl))
  have hh := (s.tolerance.div (s.C 2)).mul s.density
  have hx := s.axis.pow 3900
  have hi := (s.phase hy).div (s.C 2)
  have hc := (s.density.pow 2).mul s.width
  exact ⟨h _ hh.pos (hc.le (((s.unit.div s.log_base).mul hh).mul hi)),
    h _ hx.pos (hc.le (((s.unit.div s.log_base).mul hx).mul hi))⟩

def clips (u : Repulsion) (N : ℕ) (K b : ℝ) (s : Base L x y) : Prop :=
  ∀ ψ : Wave (Site L), State u N ψ → form u ψ ≤ Jade.bound K x y*𝑽 →
    ∃ M ≤ N, ∃ φ : Wave (Site L), ∃ S : Finset (Site L), ∃ D : Site L → Wave (Site L),
      State .hard M φ ∧ Particles s M ∧ (S.card:ℝ) ≤ x^3900*𝑽 ∧ Nettle.Localized S D ∧
      Truncated.cost (parameter u) φ ≤ Nettle.expense b φ D ∧ Nettle.expense b φ D ≤ form u ψ

theorem compress (s : Base L x y) (hy : ample 𝒶 y) (hd : 𝑰₁/2 ≤ Jade.ceiling K y)
    (hp₀ : 0 < 𝑷) (hb : 𝑷⁻¹ ≤ b) (ht : b+μ ≤ u.strength/2) (hμ : 1/y ≤ μ)
    (h₁ : (1-𝒆/2)*𝒏 ≤ density L N) (h₂ : density L N ≤ (1+𝒆)*𝒏) :
    clips u N K b s := by
  intro ψ hψ he
  have hv := volume_pos L
  have hp : ∀ M, (1-𝒆)*𝒏 ≤ density L M → density L M ≤ density L N → Particles s M := by
    intro M hl hu
    have hh := hu.trans h₂
    rw [density,le_div_iff₀ hv] at hl
    rw [density,div_le_iff₀ hv] at hh
    rw [mul_assoc] at hl hh
    exact ⟨hl,hh⟩
  have hm := (div_pos one_pos s.pos).trans_le hμ
  obtain ⟨h₃,h₄⟩ := short s hy hd hμ
  rw [show 𝒆/2*𝒏 = (1-𝒆/2)*𝒏-(1-𝒆)*𝒏 by ring] at h₃
  obtain ⟨M,hM,φ,S,D,hφ,_,hD,hl,hN,hc,hg,hk⟩ := Nettle.tight hψ hp₀ hb hm ht h₁ h₃ he
  refine ⟨M,hM,φ,S,D,hφ,hp M hl hN,?_,hD,hc,hg⟩
  apply le_of_mul_le_mul_left _ hm
  rw [←mul_assoc]
  exact hk.trans (mul_le_mul_of_nonneg_right h₄ hv.le)

end Fig
end Moat
