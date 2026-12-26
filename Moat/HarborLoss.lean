module

public import Moat.Harbor

/-! # Choose the leakage and the two small-arc tolerances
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

theorem loss (B : ℝ) (he : 0 < ε) :
    ∃ β m b : ℝ, 0 < β ∧ 4000000^3/β^2 ≤ ε^2/2 ∧ 0 < m ∧ m ≤ ε ∧ 0 < b ∧
      4*(m+β^2*m+b^2*(2*(12*B))) ≤ ε^2 := by
  obtain ⟨β,hβ,h⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (eventually_price (a:=4000000^3) (show 0 < ε^2/2 by positivity))).exists
  have hb := zero_lt_one.trans_le hβ
  have hi : ∀ᶠ y : ℝ in 𝓝[>] 0, 4*(y+β^2*y+y^2*(2*(12*B))) < ε^2 := by
    refine right (by fun_prop) continuous_const ?_
    simpa using pow_pos he 2
  obtain ⟨m,⟨hm,hm'⟩,hp⟩ := ((positive.and (below he)).and hi).exists
  exact ⟨β,m,m,hb,(div_le_iff₀ (by positivity)).mpr
    (h.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hβ (by decide)) (by positivity))),
    hm,hm',hm,hp.le⟩

theorem margin (K : ℝ) (ha : 0 < a) :
    ∃ μ : ℝ, 0 < μ ∧ K*μ ≤ a := by
  have hi : ∀ᶠ μ : ℝ in 𝓝[>] 0, K*μ < a :=
    right (by fun_prop) continuous_const (by simpa using ha)
  obtain ⟨μ,hμ,h⟩ := (positive.and hi).exists
  exact ⟨μ,hμ,h.le⟩

theorem count (hξ : 0 < ξ) :
    ∃ n : ℕ, 1 ≤ n ∧ 150000 ≤ n*ξ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (150000/ξ))
  have hs : (1:ℝ) ≤ n := le_trans (le_max_left ..) hn.le
  exact ⟨n,by exact_mod_cast hs,(div_le_iff₀ hξ).mp (le_trans (le_max_right ..) hn.le)⟩

end Harbor
end Moat
