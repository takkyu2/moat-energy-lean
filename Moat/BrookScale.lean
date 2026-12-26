module

public import Moat.Brook

/-! # All radial inequalities for the small arcs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Brook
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


open Moat.LakeTip Moat.Shoal
local notation "𝜇" => (a*x*z)
local notation "𝑗" => ⌈z^4⌉₊
local notation "𝑋" => (x*z)

omit [NeZero L] in
theorem scale (p : Zone x z) (hR : 8 ≤ R) (hH : 3 ≤ H) (hδ : 0 < δ) (hh : H ≤ δ*z)
    (h₁ : 10^50*R*𝑋 ≤ δ) (h₂ : R^2*𝑋 ≤ δ^3) (h₃ : 1 ≤ δ*z)
    (h₄ : R^2*(x*z^9) ≤ 1) (he : 𝒆 ≤ d) (hd : d ≤ 𝑋) (hl : 1 ≤ 𝒉*L) :
    Thicket.Scale L 𝑗 𝒉 𝒓 d 𝒘 (√α*𝒘) α := by
  have hx := p.pos
  have hz := p.zpos
  have hh' := Crest.width_pos p hδ
  refine ⟨depth_pos p (by linarith),hl,Shoal.reach p hH,low p hR hδ hh he,?_,?_,
    p.width_pos,(span p hR).1,?_,?_,mul_comm _ _ |>.le⟩
  · refine le_trans ?_ he
    rw [angular]
    linarith only [mul_le_mul_of_nonneg_right h₁ (mul_pos hx hz).le]
  · refine le_trans ?_ (pow_le_pow_left₀ hh'.le he 3)
    rw [angular]
    linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (x*z)^3 by positivity)]
  · refine le_trans ?_ (pow_le_pow_left₀ hh'.le he 2)
    rw [Ascent.width,angular]
    field_simp
    have hv : 1 ≤ δ*z^2 := h₃.trans (mul_le_mul_of_nonneg_left
      (le_self_pow₀ p.one (by decide : 2 ≠ 0)) hδ.le)
    linarith only [one_le_pow₀ hv (n:=2)]
  refine (mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans ?_
  rw [Ascent.width]
  field_simp
  linarith only [h₄]

end Brook
end Moat
