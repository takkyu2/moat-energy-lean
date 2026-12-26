module

public import Moat.InletWindow

/-! # Cancellation of the density in the supplementary norm loss
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Inlet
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


open Moat.LakeTip Moat.Contour
variable {C₀ R₀ R₁ R₂ B₀ γ κ ρ ρ₀ τ₀ Λ D F β β₀ c g η : ℝ}
    {I : Type} [Fintype I] [Nonempty I]

open Moat.Harbor Moat.Axial
local notation "𝒗" => (K*x^2*z^2)
local notation "𝑟" => (R₂*x^2*z^2)
local notation "𝒔" => (R*x^2*z^2)
local notation "𝒖" => (Λ*Ascent.width x z)
local notation "𝒕" => (√α*Ascent.width x z)
local notation "𝑋" => (x*z)
local notation "𝑩" => (B₀*Ascent.width x z)
local notation "𝒊" => (Ascent.inner x z)

omit [Nonempty I] in
theorem fee (p : Zone x z)
    (h₁ : Mirror.fee I d*(96*(8*R₂)*√α*4000000)/m ≤ ε^2/2)
    (h₂ : 4000000^3/β^2 ≤ ε^2/2) :
    Escort.price I d 𝑟 𝒕 (m*x^4) β ≤ ε^2 := by
  have hx := p.pos
  have hz := p.zpos
  have he : 96*(8*𝑟)*𝒕*4000000 = (96*(8*R₂)*√α*4000000)*x^4 := by
    rw [Ascent.width]
    field_simp
  rw [Escort.price,he,←mul_assoc,mul_div_mul_right _ _ (by positivity : x^4 ≠ 0)]
  linarith only [h₁,h₂]

theorem basic (p : Zone x z) (hR : 0 < R) (hR' : R ≤ 1) (hK : 8 ≤ K)
    (h₁ : 14*R ≤ R₁) (h₂ : R₂ = 100*(32*n)*K) (h₃ : 1 ≤ n) :
    0 < 𝒔 ∧ 𝒔 ≤ 𝒗 ∧ 14*𝒔 ≤ R₁*x^2*z^2 ∧ 𝑟 = 100*(32*n)*𝒗 ∧
      𝒗 ≤ 𝑟 ∧ 𝑟 = (R₂/R)*𝒔 ∧ extent (R₂/R)*𝒔 = 28*𝒔+2*𝑟 := by
  have hx := p.pos
  have hz := p.zpos
  have he : 0 < K := by linarith
  have hv : 0 < 𝒗 := by positivity
  have ht : 𝑟 = (R₂/R)*𝒔 := by field_simp
  have hu : 𝑟 = 100*(32*n)*𝒗 := by rw [h₂];ring
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h₃
  have hm : 0 ≤ x^2*z^2 := by positivity
  refine ⟨by positivity,?_,?_,hu,?_,ht,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right (show R ≤ K by linarith) hm]
  · linarith only [mul_le_mul_of_nonneg_right h₁ hm]
  · linarith only [mul_le_mul_of_nonneg_right hn hv.le,hv,hu]
  unfold extent
  linarith only [ht]

theorem chain (p : Zone x z) (hα : 0 < α) (hα' : α ≤ 1)
    (hB : 1 ≤ B₀) (hΛ : B₀ ≤ Λ) (hu : 𝒖 ≤ 𝒔/4)
    (hs : 0 < 𝒔) (hv : 𝒔 ≤ 𝒗) (hi : 𝒗 < 𝒊) :
    0 < 𝒕 ∧ 𝒕 ≤ 𝒘 ∧ 𝒘 ≤ 𝑩 ∧ 𝑩 ≤ 𝒖 ∧ 𝒖 ≤ 𝒗 ∧ 𝒖 < 𝒊 := by
  have hw := p.width_pos
  have he : 𝒖 ≤ 𝒗 := by linarith only [hs,hv,hu]
  exact ⟨by positivity,mul_le_of_le_one_left hw.le ((sqrt_le_sqrt hα').trans_eq sqrt_one),
    le_mul_of_one_le_left hw.le hB,mul_le_mul_of_nonneg_right hΛ hw.le,he,he.trans_lt hi⟩

end Inlet
end Moat
