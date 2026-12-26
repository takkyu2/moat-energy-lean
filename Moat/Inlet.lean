module

public import Moat.HarborCost

/-! # Ordering of the small radial scales for fixed parameters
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

theorem radii (hH : 1 ≤ H) (hR : 0 < R) (hB : 1 ≤ B₀) (_hΛ : B₀ ≤ Λ)
    (hτ : 0 < τ₀) (hγ : 0 < γ) (hα : 0 < α) :
    ∀ᶠ z : ℝ in atTop, ∀ x, Zone x z →
      Ascent.width x z ≤ τ₀ ∧ B₀*Ascent.width x z ≤ γ ∧
      2*x^4 ≤ B₀*Ascent.width x z ∧ K*x^2*z^2 < Ascent.inner x z ∧
      Λ*Ascent.width x z ≤ (R*x^2*z^2)/4 ∧ depth H x z ≤ √α*Ascent.width x z := by
  have hh := zero_lt_one.trans_le hH
  have hb := zero_lt_one.trans_le hB
  filter_upwards [eventually_price (a:=4*Λ) hR,eventually_gt_atTop K,
    Shoal.small (by decide : 1 < 100) hτ,Shoal.tiny (by decide : 1 < 100) hb hγ,
    Shoal.small (by decide : 1 < 100) (show (0:ℝ)<1/2 by norm_num),
    Shoal.tiny (by decide : 1 < 100) hh (sqrt_pos.mpr hα)]
    with z he hk ht hg hs ha x p
  have hx := p.pos
  have hz := p.zpos
  have h₀ : (Ascent.width x z) ≤ ((x*z)) := by
    rw [Ascent.width]
    field_simp
    exact p.tiny.trans (one_le_pow₀ p.one)
  have h₁ : ((x*z)) ≤ 1/2 := by simpa using hs x p
  refine ⟨h₀.trans (by simpa using ht x p),(mul_le_mul_of_nonneg_left h₀ hb.le).trans
    (by simpa using hg x p),?_,?_,?_,?_⟩
  · rw [Ascent.width]
    field_simp
    linarith only [hB,pow_le_pow_left₀ (mul_pos hx hz).le h₁ 2]
  · rw [Ascent.inner]
    field_simp
    exact hk.trans_le (le_self_pow₀ p.one (by decide))
  · rw [Ascent.width]
    field_simp
    linarith only [he,mul_le_mul_of_nonneg_left
      (le_self_pow₀ p.one (by decide : 4 ≠ 0)) hR.le]
  rw [depth,Ascent.width]
  field_simp
  linarith only [ha x p]

end Inlet
end Moat
