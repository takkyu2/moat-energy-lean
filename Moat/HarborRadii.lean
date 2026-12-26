module

public import Moat.HarborLoss

/-! # Order of the radial and angular choices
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

theorem radii (C : ℝ) (hb : 0 < b) (hμ : 0 < μ) :
    ∃ M R : ℝ, 1 ≤ M ∧ C ≤ b*M^3 ∧ 8 ≤ R ∧ C ≤ b*√(R/8) ∧ 6 ≤ μ*√R := by
  obtain ⟨M,hm,h⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (eventually_price (a:=C) hb)).exists
  have he : Tendsto Real.sqrt atTop atTop := Real.tendsto_sqrt_atTop
  obtain ⟨R,⟨hr,hu⟩,hv⟩ := (((eventually_ge_atTop (8:ℝ)).and
    ((he.comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<8))).eventually
      (eventually_price (a:=C) hb))).and (he.eventually (eventually_price (a:=6) hμ))).exists
  exact ⟨M,R,hm,h.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hm (by decide)) hb.le),hr,hu,hv⟩

theorem angle (I : Type) [Fintype I] (d R R₂ m : ℝ) (he : 0 < ε) (hμ : 0 < μ) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1/32 ∧ 3*√(√α) ≤ μ ∧ √R*√α ≤ μ ∧
      Mirror.fee I d*(96*(8*R₂)*√α*4000000)/m ≤ ε^2/2 := by
  have h₁ : ∀ᶠ α : ℝ in 𝓝[>] 0, 3*√(√α) < μ :=
    right (by fun_prop) continuous_const (by simpa using hμ)
  have h₂ : ∀ᶠ α : ℝ in 𝓝[>] 0, √R*√α < μ :=
    right (by fun_prop) continuous_const (by simpa using hμ)
  have h₃ : ∀ᶠ α : ℝ in 𝓝[>] 0, Mirror.fee I d*(96*(8*R₂)*√α*4000000)/m < ε^2/2 :=
    right (by fun_prop) continuous_const (by simpa using (show 0 < ε^2/2 by positivity))
  obtain ⟨α,⟨⟨⟨h,h'⟩,ha⟩,hb⟩,hc⟩ := ((((positive.and
    (below (by norm_num : (0:ℝ)<1/32))).and h₁).and h₂).and h₃).exists
  exact ⟨α,h,h',ha.le,hb.le,hc.le⟩

end Harbor
end Moat
