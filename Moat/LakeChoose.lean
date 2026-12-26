module

public import Moat.LakeCover

/-! # Choosing the depth first and then the tip scale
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


theorem allowance_pos (hc : 0 < C) (hH : 1 ≤ H) : 0 < allowance C H := by
  have := zero_lt_one.trans_le hH
  unfold allowance
  positivity

theorem fixed (hc : 0 < C) (hH : 1 ≤ H) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, fixedPart δ C H ≤ allowance C H/2 := by
  have hh := zero_lt_one.trans_le hH
  have h₀ : fixedPart 0 C H < allowance C H/2 := by
    simp only [fixedPart,sqrt_zero,mul_zero,zero_mul,zero_add,allowance]
    field_simp
    norm_num
  have ht : Tendsto (fun δ => fixedPart δ C H) (𝓝[>] 0) (𝓝 (fixedPart 0 C H)) :=
    (show Continuous (fun δ => fixedPart δ C H) by
      unfold fixedPart; fun_prop).continuousWithinAt
  exact (ht.eventually_lt_const h₀).mono (fun _ h => h.le)

theorem deep (_hc : 0 < C) (_hM : 1 ≤ M) (hb : 0 < b) :
    ∀ᶠ H : ℝ in atTop, 1 ≤ H ∧ (96*M*H+10)*allowance C H ≤ b^2 ∧
      C^2*M ≤ b^2*H ∧ C ≤ b*H := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_price (a:=(96*M+10)*100000*C^2) (pow_pos hb 2),
    eventually_price (a:=C^2*M) (pow_pos hb 2),eventually_price (a:=C) hb]
    with H hH h₀ h₁ h₂
  have hh := zero_lt_one.trans_le hH
  refine ⟨hH,?_,h₁,h₂⟩
  rw [allowance,←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h₀ hh.le,mul_le_mul_of_nonneg_right hH (sq_nonneg C)]

theorem sizes (hc : 0 < C) (hb : 0 < b) (hM : 1 ≤ M) (hm : C ≤ b*M^3)
    (hR : 8 ≤ R) (hr : C ≤ b*√(R/8)) (hB : 1 ≤ B) (hu : C^2 ≤ b^2*B) :
    ∀ᶠ H : ℝ in atTop, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ z : ℝ in atTop,
      Sizes C H M R B δ b z ∧
      ∀ x, Zone x z → ∀ L : ℕ, ∀ [NeZero L], 1 ≤ (depth H x z)*L →
        ∀ N (ψ : Wave (Site L)), Low ψ N C x z →
        escaped ψ N (angular δ x z) (depth H x z) ≤ allowance C H*(x^4*volume L) := by
  filter_upwards [deep hc hM hb] with H he
  obtain ⟨hH,hs,ht,hc'⟩ := he
  have hi : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  filter_upwards [fixed hc hH,hi.eventually_lt_const zero_lt_one,eventually_mem_nhdsWithin]
    with δ hf hd' hd
  change 0 < δ at hd
  change δ < 1 at hd'
  filter_upwards [Crest.finite hc (allowance_pos hc hH) hH hd hd'.le hf,
    eventually_price (a:=slopeCost 1 C H) hb,eventually_price (a:=C) (mul_pos hb hd),
    eventually_price (a:=H) (mul_pos (pow_pos hb 2) hd),eventually_price (a:=H) hb]
    with z hp h₀ h₁ h₂ h₃
  refine ⟨⟨hH,hM,hR,hB,hb,hd,hd'.le,hs,ht,hc',hm,hr,hu,h₀,h₁,h₂,h₃⟩,?_⟩
  intro x p L _ hL N ψ hψ
  rw [escaped,←mul_assoc,sub_le_iff_le_add']
  exact hp x p L hL N ψ hψ.hard hψ.count hψ.ke

theorem uniform (hc : 0 < C) (hb : 0 < b) (hM : 1 ≤ M) (hm : C ≤ b*M^3)
    (hR : 8 ≤ R) (hr : C ≤ b*√(R/8)) (hB : 1 ≤ B) (hu : C^2 ≤ b^2*B) :
    ∀ᶠ H : ℝ in atTop, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ z : ℝ in atTop,
      ∀ x, Zone x z → ∀ L : ℕ, ∀ [NeZero L], 1 ≤ (depth H x z)*L →
      ∀ N (ψ : Wave (Site L)), Low ψ N C x z →
      ∀ d, angular δ x z ≤ d → d ≤ angular M x z → d ≤ 1 →
      ∀ j : ℕ, √j ≤ 2*z^2 →
      Meadow.rate ψ N j (angular δ x z) d (angular M x z) (depth H x z) (R*x^2*z^2)
        (B*Ascent.width x z) ≤ 10^65*b*(x^4*volume L) := by
  filter_upwards [sizes hc hb hM hm hR hr hB hu] with H h₀
  filter_upwards [h₀] with δ h₁
  filter_upwards [h₁] with z h₂ x p L _ hL N ψ hψ d hd hd' hd₀ j hj
  exact center hψ h₂.1 hd hd' hd₀ hj (fun o => h₂.2 x p L hL N _ (hψ.spin o))

end LakeTip
end Moat
