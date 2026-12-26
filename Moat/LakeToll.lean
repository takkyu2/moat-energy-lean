module

public import Moat.LakeTip

/-! # Cost of radial moves from a low tip
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace LakeTip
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


theorem toll_at (p : Low ψ N C x z) (hH : 1 ≤ H) (hM : 1 ≤ M)
    (hb : 0 < b) (h₁ : C^2*M ≤ b^2*H) (h₂ : C ≤ b*H) (ht : t ≤ 𝑨) :
    toll ψ N t 𝒉 ≤ 3*b*𝑆 := by
  have hx := p.pos
  have hz := p.zpos
  have hv := volume_pos L
  have hh := zero_lt_one.trans_le hH
  have hu := zero_lt_one.trans_le hM
  have hc := p.coeff
  have ht' := depth_pos p.toZone hH
  have h₃ : √𝑨*Spectral.cost ψ 𝒉 ≤ b*𝑆 := by
    rw [Spectral.cost,←sqrt_mul (Crest.width_pos p.toZone hu).le,sqrt_le_iff]
    refine ⟨by positivity,(mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left p.ke hv.le) ht'.le) (Crest.width_pos p.toZone hu).le).trans ?_⟩
    rw [angular,depth]
    field_simp
    linarith only [h₁]
  have h₄ : √(kinetic ψ*N)/𝒉 ≤ 2*b*𝑆 := by
    rw [sqrt_mul' _ (Nat.cast_nonneg _),div_le_iff₀ ht']
    refine p.product.trans ?_
    rw [depth]
    field_simp
    linarith only [h₂]
  rw [toll]
  have h₅ := (mul_le_mul_of_nonneg_right (sqrt_le_sqrt ht)
    (by unfold Spectral.cost; positivity)).trans h₃
  linarith only [h₄,h₅]

theorem above (p : Low ψ N C x z) (hd : 0 < δ) (hb : 0 < b)
    (h₀ : C ≤ b*δ*z) (ht : 𝒆^2 ≤ t) : Spectral.cost ψ t ≤ b*𝑆 := by
  have hx := p.pos
  have hz := p.zpos
  have hp := p.coeff
  have hu := Crest.width_pos p.toZone hd
  refine shell p ((sq_pos_of_pos hu).trans_le ht) hb
    (le_trans ?_ (mul_le_mul_of_nonneg_left ht (sq_nonneg _)))
  rw [angular,Ascent.width]
  field_simp
  have he : C ≤ b*δ*z^2 := h₀.trans (mul_le_mul_of_nonneg_left
    (le_self_pow₀ p.one (by decide)) (by positivity))
  linarith only [pow_le_pow_left₀ hp.le he 2]

end LakeTip
end Moat
