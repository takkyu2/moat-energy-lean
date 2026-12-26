module

public import Moat.HarborRadii

/-! # Choose a common majorant and the nested fixed cutoffs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Harbor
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

theorem majorant (I : Type) [Fintype I] (d ξ c α C₀ : ℝ) :
    ∃ C : ℝ, 4 ≤ C ∧ (1+ξ)*π ≤ C ∧ c/(2*π*α) ≤ C ∧ Tariff.checkBound α ≤ C ∧
      Tariff.price ξ ξ ≤ C^2 ∧ α⁻¹ ≤ C ∧ C₀^2 ≤ C ∧
      4*Roving.cost I d (Tariff.price ξ ξ) ≤ C := by
  apply Eventually.exists (f:=atTop)
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_ge_atTop ((1+ξ)*π),
    eventually_ge_atTop (c/(2*π*α)),eventually_ge_atTop (Tariff.checkBound α),
    eventually_ge_atTop (Tariff.price ξ ξ),eventually_ge_atTop (α⁻¹),
    eventually_ge_atTop (C₀^2),eventually_ge_atTop (4*Roving.cost I d (Tariff.price ξ ξ))]
    with C hc h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact ⟨hc,h₁,h₂,h₃,h₄.trans (le_self_pow₀ (by linarith : 1 ≤ C) (by decide)),h₅,h₆,h₇⟩

theorem cut (C₀ : ℝ) (hC : 4 ≤ C) (ha : 0 < a) (hb : 0 < b) (hr : 0 < R₂) :
    ∃ B₀ Λ R₁ : ℝ, 1 ≤ B₀ ∧ C₀^2 ≤ b^2*B₀ ∧ B₀ ≤ Λ ∧ 0 < R₁ ∧ R₁ ≤ R₂ ∧
      Cutback.price C (1+C) Conduit.frameBudget R₁ R₂ Λ B₀ ≤ a := by
  obtain ⟨B,⟨hB,hu⟩,he⟩ := (((eventually_ge_atTop (1:ℝ)).and
    (eventually_price (a:=C₀^2) (pow_pos hb 2))).and
    (eventually_price (a:=Cutback.amount C (1+C) Conduit.frameBudget) ha)).exists
  let Λ := max B (R₂*B^2)
  have hΛ : B ≤ Λ := le_max_left ..
  have hp := zero_lt_one.trans_le hB
  have hq := hp.trans_le hΛ
  refine ⟨B,Λ,min R₂ (1/Λ),hB,hu,hΛ,lt_min hr (by positivity),min_le_left ..,?_⟩
  exact (Cutback.price_le (by linarith : 0 ≤ 1+C) Conduit.budget_pos.le hp hΛ
    ((le_div_iff₀ hq).mp (min_le_right ..)) (le_max_right ..) C).trans
    ((div_le_iff₀ hp).mpr he)

theorem focal (I : Type) [Fintype I] [Nonempty I] (hd : 1 < d) (he : 0 < ε)
    (hr : 0 < R₁) (hΛ : 0 < Λ) :
    ∃ β₀ R : ℝ, 0 < β₀ ∧ 0 < R ∧ R ≤ 1 ∧ 14*R ≤ R₁ ∧
      Beacon.fee I d * (R*Λ) + 1/β₀^2 ≤ ε^2 := by
  obtain ⟨β,hβ,h⟩ := (Beacon.choose I hd he).exists
  obtain ⟨R,⟨⟨hu,hv⟩,hw⟩,hf⟩ := (((positive.and (below zero_lt_one)).and
    (below (show 0 < R₁/14 by positivity))).and (h Λ hΛ)).exists
  exact ⟨β,R,hβ,hu,hv,by linarith only [hw],hf⟩

end Harbor
end Moat
