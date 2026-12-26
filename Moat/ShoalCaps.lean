module

public import Moat.ShoalCapture

/-! # Particle, width and area conditions at the central boundary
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

theorem caps (p : Zone x z) (hM : 1 ≤ M) (hH : 1 ≤ H)
    (hd : 0 < δ) (hδ : 8*128*δ ≤ 1) (hδ' : 1000000*128*δ*H ≤ 1/2)
    (he : 32*𝒆 ≤ d) (he' : d ≤ 128*𝒆) (ha : 𝑨 ≤ 1/8000)
    (ht : x*z ≤ 1/1000000000000)
    (hw : 100000000*𝒉 ≤ 𝒆^2) (hf : 2*x^4 ≤ 𝒉)
    (hl : 1 ≤ 𝒉*L) (hN : 𝑆/2 ≤ N) (hN' : (N:ℝ) ≤ 2*x^4*𝑉) :
    Meadow.Caps L N 𝒆 d 𝑨 𝒉 := by
  have hx := p.pos
  have hz := p.zpos
  have hv := volume_pos L
  have hh := depth_pos p hH
  have h₀ := Crest.width_pos p hd
  have h₁ : 𝒆 ≤ d := by linarith only [h₀,he]
  have h₂ : 8*d ≤ x*z := by
    unfold angular at he'
    linarith only [he',mul_le_mul_of_nonneg_right hδ (mul_pos hx hz).le]
  have h₃ : d ≤ 𝑨 := by
    rw [angular]
    linarith only [h₂,mul_le_mul_of_nonneg_right hM (mul_pos hx hz).le,mul_pos hx hz]
  refine ⟨⟨h₀,he,by linarith only [ht,h₂],hh,by linarith only [hw,hh],hl,?_,?_⟩,
    ?_,ha,?_,hN'.trans (mul_le_mul_of_nonneg_right hf hv.le)⟩
  · refine le_trans ?_ hN
    rw [mul_div_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ hv.le
    have hq : 𝒆*𝒉 = δ*H*x^4 := by rw [angular,depth];field_simp
    linarith only [mul_le_mul_of_nonneg_right hδ' (show 0 ≤ x^4 by positivity),
      mul_le_mul_of_nonneg_right he' hh.le,hq]
  · exact hN'.trans (mul_le_mul_of_nonneg_right
      ((by linarith only [hf,hh,hw] : 2*x^4 ≤ 𝒆^2).trans (pow_le_pow_left₀ h₀.le h₁ 2)) hv.le)
  · rw [angular]
    linarith only [h₂,mul_le_mul_of_nonneg_right hM (mul_pos hx hz).le]
  exact hw.trans (pow_le_pow_left₀ h₀.le (h₁.trans h₃) 2)

end Shoal
end Moat
