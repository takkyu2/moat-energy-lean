module

public import Moat.ShoalRegion

/-! # Compatibility of the central region with the small-arc grid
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

theorem tiny {i : ℕ} (hi : i < 100) (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ z : ℝ in atTop, ∀ x, Zone x z → a*(x*z^i) ≤ b := by
  filter_upwards [small hi (div_pos hb ha)] with z h x p
  exact (le_div_iff₀' ha).mp (h x p)

theorem region_choice (hM : 1 ≤ M) (hH : 3 ≤ H) (hR : 8 ≤ R) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ z : ℝ in atTop, ∀ x, Zone x z →
    ∀ L : ℕ, ∀ [NeZero L], 1 ≤ depth H x z * L →
    ∀ N : ℕ, x^4*volume L/2 ≤ N → (N:ℝ) ≤ 2*x^4*volume L →
    ∀ d, 32*angular δ x z ≤ d → d ≤ 128*angular δ x z →
    ∀ r, R*x^2*z^2 ≤ r → r ≤ d →
      ∃ j : ℕ, √j ≤ 2*z^2 ∧ Meadow.Region L N j (angular δ x z) d (angular M x z)
        (depth H x z) (R*x^2*z^2) r := by
  have hH' : 1 ≤ H := by linarith
  have hi : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hi' : Tendsto (fun δ => 1000000*128*δ*H) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [ContinuousWithinAt] using
      (show Continuous (fun δ : ℝ => 1000000*128*δ*H) by fun_prop).continuousWithinAt
        (x:=0) (s:=Set.Ioi (0:ℝ))
  filter_upwards [hi.eventually_lt_const (by norm_num : (0:ℝ)<1/1024),
    hi'.eventually_lt_const (by norm_num : (0:ℝ)<1/2),eventually_mem_nhdsWithin]
    with δ hd' ht hd
  change 0 < δ at hd
  change δ < 1/1024 at hd'
  have hδ : 8*128*δ ≤ 1 := by linarith
  filter_upwards [Crest.valid hH' hd (by linarith),eventually_price (a:=H) hd,
    tiny (by decide : 1 < 100) (zero_lt_one.trans_le hM) (by norm_num : (0:ℝ)<1/8000),
    small (by decide : 1 < 100) (by norm_num : (0:ℝ)<1/1000000000000)]
    with z hw he hm hx x p L _ hL N hN hN' d h₁ h₂ r hr hr'
  have h₃ := caps p hM hH' hd hδ ht.le h₁ h₂ (by
    simpa [angular,mul_assoc] using hm x p) (by simpa using hx x p)
    (hw x p).2.1 (hw x p).2.2 hL hN hN'
  refine region p hH hR hd h₃ he ?_ hr hr'
  unfold angular at h₂
  linarith only [mul_le_mul_of_nonneg_right hδ (mul_pos p.pos p.zpos).le,h₂,mul_pos p.pos p.zpos]

end Shoal
end Moat
