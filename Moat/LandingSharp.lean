module

public import Moat.LandingChoice
public import Moat.Leading

/-! # Exact leading coefficient after the canonical thermodynamic limit
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Landing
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

open Moat.Inlet

theorem monotone (ψ : Wave (Site L)) (h : a ≤ b) :
    Truncated.band a ψ ≤ Truncated.band b ψ := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2.trans h⟩
  intro k _ _
  positivity

theorem band (hC : 0 < C) (hb : 0 < b) (hD : D < 1/phaseI) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in 𝓝[>] (0:ℝ), ∀ᶠ L in atTop,
      ∀ [NeZero L] {N} {ψ : Wave (Site L)}, State .hard N ψ →
        (1-ε)*n ≤ Moat.density L N → Moat.density L N ≤ (1+ε)*n →
        kinetic ψ ≤ C*diluteScale n * volume L →
        D*diluteScale n * volume L ≤ Truncated.band b ψ := by
  have he := lt_min zero_lt_one (sqrt_pos.mpr hb)
  obtain ⟨ε,hε,_,hh⟩ := choose (sqrt_pos.mpr hC) he (min_le_left ..) hD
  have hle := (pow_le_pow_left₀ he.le (min_le_right ..) 2).trans_eq (sq_sqrt hb.le)
  refine ⟨ε,hε,Ascent.transfer ?_⟩
  filter_upwards [hh] with z hz x p
  filter_upwards [hz x p] with L hl L₀ N ψ hψ hn hn' hk
  have hv := volume_pos L
  rw [p.price] at hk ⊢
  apply le_trans _ (monotone ψ hle)
  exact hl hψ ((le_div_iff₀ hv).mp hn) ((div_le_iff₀ hv).mp hn')
    (by rwa [sq_sqrt hC.le])

end Landing

/-- The sharp leading asymptotic, for all positive finite interactions and hard core. -/
theorem sharp_leading {γ : ℝ} (hγ : 0 < γ) (u : Repulsion) : Spec.Leading γ u :=
  Truncated.leading_of_band hγ u (fun _ _ _ hc hb _ hd => Landing.band hc hb hd)

theorem sublinear_residual {γ : ℝ} (hγ : 0 < γ) (u : Repulsion) :
    Tendsto (fun n => residual γ u n / ell n) (𝓝[>] 0) (𝓝 0) :=
  (Dilute.leading_iff hγ u).mp (sharp_leading hγ u)

end Moat
