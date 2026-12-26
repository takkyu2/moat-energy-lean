module

public import Moat.ShoalCaps

/-! # One common choice of shells for the central estimate
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Shoal
open Moat.Chords Moat.Cloud Moat.Across Moat.Spectral
open Moat.Dual Moat.Aperture Moat.Record Moat.Side Moat.Ascent Moat.Crest
variable {L N j n : ℕ} [NeZero L] {ψ : Wave (Site L)}
    {x z C H M R B δ d h t r θ τ α b a m ε ξ u v w A K μ : ℝ}
local notation "𝑉" => volume L
local notation "𝑆" => (x^4*volume L)
local notation "𝑨" => angular M x z
local notation "𝒆" => angular δ x z
local notation "𝒉" => depth H x z
local notation "𝒘" => Ascent.width x z
local notation "𝒓" => (R*x^2*z^2)


open Moat.LakeTip

omit [NeZero L] in
theorem region (p : Zone x z) (hH : 3 ≤ H) (hR : 8 ≤ R)
    (hp : 0 < δ) (c : Meadow.Caps L N 𝒆 d 𝑨 𝒉) (hδ : H ≤ δ*z)
    (ha : d ≤ x*z) (hl : 𝒓 ≤ r) (hr : r ≤ d) :
    ∃ j : ℕ, √j ≤ 2*z^2 ∧ Meadow.Region L N j 𝒆 d 𝑨 𝒉 𝒓 r := by
  have hx := p.pos
  have hz := p.zpos
  have hs := c.small
  have hd := c.toScales.pos
  have hh := c.low
  have hu := c.depth
  obtain ⟨j,hj,ht,ht'⟩ := levels p hH (by linarith only [hu,hs])
  have h₀ : x^2*z^2 ≤ 𝒓/8 := by
    linarith only [mul_le_mul_of_nonneg_right hR (show 0 ≤ x^2*z^2 by positivity)]
  have h₁ : 𝒉 ≤ d*(𝒓/8) := by
    refine le_trans ?_ (mul_le_mul (show 𝒆 ≤ d by linarith only [c.start,c.delta])
      h₀ (by positivity) hd.le)
    rw [angular,depth]
    field_simp
    rw [mul_comm (z^4)]
    exact hδ.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ p.one (by decide : 4 ≠ 0))
      hp.le)
  have h₂ : 𝒉 ≤ 𝒓/8 := h₁.trans (mul_le_of_le_one_left
    ((by positivity : 0 < x^2*z^2).le.trans h₀) (by linarith only [hs]))
  refine ⟨j,hj,c,?_,h₁,c.fine.trans (mul_le_mul_of_nonneg_right h₂ (by positivity)),
    by linarith only [h₂,hh],hl,hr,ht,ht'⟩
  refine (pow_le_pow_left₀ hd.le ha 4).trans ?_
  rw [depth]
  field_simp
  linarith only [p.use (by decide : 5 ≤ 100),hH]

end Shoal
end Moat
