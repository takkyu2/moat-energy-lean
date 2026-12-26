module

public import Moat.InletArcs

/-! # Large enough boxes at fixed density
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

theorem big (ha : 0 < a) : ∀ᶠ L : ℕ in atTop, 1 ≤ a*L :=
  tendsto_natCast_atTop_atTop.eventually (eventually_price ha)

theorem step (ha : 0 < a) : ∀ᶠ L : ℕ in atTop, Atlas.step L ≤ a := by
  filter_upwards [eventually_gt_atTop (0:ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_price (a:=2*π) ha)] with L hl he
  exact (div_le_iff₀ (show (0:ℝ) < L by exact_mod_cast hl)).mpr he

theorem mesh (p : Zone x z) (hH : 1 ≤ H) (hF : 3 ≤ F)
    (hη : 0 < η) (hρ : 0 < ρ₀) (hR : 0 < R) :
    ∀ᶠ L : ℕ in atTop, 1 ≤ x^3/z * L ∧ Atlas.step L ≤ η*𝒊 ∧
      Atlas.step L ≤ 𝒘 ∧ 4*Atlas.step L ≤ ρ₀*𝒘 ∧
      1 ≤ 𝒉*L ∧ 1 ≤ depth F x z*L ∧ 1 ≤ 𝒔/16*L ∧ 1 ≤ 𝒘*L := by
  have hx := p.pos
  have hz := p.zpos
  have hw := p.width_pos
  have hi : 0 < 𝒊 := by unfold Ascent.inner;positivity
  filter_upwards [big (show 0 < x^3/z by positivity),step (mul_pos hη hi),
    step hw,step (show 0 < ρ₀*𝒘/4 by positivity),big (depth_pos p hH),
    big (depth_pos p (show 1 ≤ F by linarith)),big (show 0 < 𝒔/16 by positivity),big hw]
    with L h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  exact ⟨h₁,h₂,h₃,by linarith only [h₄],h₅,h₆,h₇,h₈⟩

end Inlet
end Moat
