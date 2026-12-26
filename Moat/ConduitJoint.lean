module

public import Moat.ConduitLow

/-! # A simultaneous estimate for the two actual channels at arbitrary final radii
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Conduit
open Moat.Chords Moat.Patchwork
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
open Moat.Receiver Moat.Ascent Moat.Mirror Moat.Cloud Moat.Spectral
variable {α c b ε β δ R₁ R₂ D Λ B₀ : ℝ}

open Moat.Cutback

theorem joint
    (I : Type) [Fintype I] [Nonempty I] (hα : 0 < α) (hc : 1 < c) (hA : 1 ≤ A)
    (hC : 2 ≤ C) (hC₁ : A*π ≤ C) (hC₂ : c/(2*π*α) ≤ C)
    (hD : 0 ≤ D) (hR : R₁ ≤ R₂) (hd : 0 < d) (hdr : d ≤ R₁)
    (he : 0 < ε) (he' : ε ≤ 1) (hβ : 0 < β) (hβ' : β ≤ 1)
    (hr : 1 < r) (ht : 0 < t) (hδ : 0 < δ) (hb : 0 ≤ b) (hC₄ : b ≤ C^2)
    (hB : 1 ≤ B₀) (hΛ : B₀ ≤ Λ) (hs : price C (1+C) D R₁ R₂ Λ B₀ ≤ t) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ z : ℝ in atTop, ∀ x, Zone x z → ∀ (L : ℕ) [NeZero L],
      1 ≤ x^3/z * L → Atlas.step L ≤ η * Ascent.inner x z →
      ∀ {K H : Type} [Fintype K] [Fintype H]
      (j : I) {N : ℕ} {ψ : Wave (Site L)} {F : Bool → H → Site L → ℝ}
      {V : Site L → Bool × K → Op I (Site L)}
      {u : Bool → K → Site L → ℝ} {w : Bool → H → Site L → ℝ}
      {X P Y Q : ℝ},
      State .hard N ψ → (N:ℝ) ≤ 2*x^4*volume L → kinetic ψ ≤ C*x^10/z^2*volume L →
      (∀ v, Receiver.inside (Ascent.inner x z) (F v)) →
      (∀ v, ∑ j, area (F v j) ≤ b*Ascent.width x z*volume L) →
      (∀ v q, ∑ j, F v j q ^ 2 ≤ C/2) →
      (∀ y k, idle r (V y k)) → (∀ y k, Relay.restricted (Ascent.inner x z) r (V y k)) →
      (∀ y v, ∑ k, ‖V y k v‖^2 ≤ C/x^4*‖v‖^2) →
      (∀ y v, ∑ k, ‖Relay.privateList r j (byAxis K F) V y k v‖^2 ≤ C/(x^2*z^2)*‖v‖^2) →
      (∀ v, Packet (d*x^2*z^2) (R₁*x^2*z^2) X P D (u v)) → (∀ v, Packet (d*x^2*z^2) (R₂*x^2*z^2) Y Q D (w v)) →
      Ends α (min η (1/2)) A u w →
      (∀ v, Receiver.inside (d*x^2*z^2) (u v)) → (∀ v, Receiver.inside (d*x^2*z^2) (w v)) →
      ∀ (σ : Site L → ℝ) (U₀ : Bool → Site L → ℝ) (f g : Site L → ℝ)
        (T : Bool → Mirror.Test I L),
      Sieve.Bounded σ → (∀ i k, |U₀ i k| ≤ C/Ascent.width x z) →
      (∀ i, area (U₀ i) ≤ b*volume L/Ascent.width x z) → Across.UnitMask f →
      (∀ k, g k ≠ 0 → height k < Ascent.inner x z ∧ |g k| ≤ height k ∧ height k^2 ≤ β^2) →
      (∀ o y, idle r (T o y)) → (∀ o y v, ‖T o y v‖ ≤ 1*‖v‖) →
      (∀ y, Ray.aligned (fun o => T o y (record I r ψ))) →
      let M := Sieve.near σ r (Ray.offset L δ x z) g f U₀ T ψ
      let S := 2*Receiver.line r F V (restrict (Λ*Ascent.width x z) u)
        (restrict (B₀*Ascent.width x z) w) ψ
      Ascent.width x z*(max (|M+S|-3*t*x^4*volume L) 0)^2 ≤
        (rate r ε c A b*(Ray.quota r T ψ+x^4*Relay.energy r V ψ) + 2*t*volume L)*
          Truncated.band (β^2) ψ := by
  have hC' : 0 < C := by linarith only [hC]
  obtain ⟨η,hη,hg⟩ := trim I (b:=b) hα hc hA hC hC₁ hC₂ hD hR hd hdr he he' hβ hβ' hr ht hB hΛ hs
  refine ⟨η,hη,?_⟩
  filter_upwards [hg,Ray.eventually_small Bool (4000000*1) C δ ht,
    eventually_price (a:=δ) (by norm_num : 0 < (1:ℝ)/20),
    eventually_price (a:=1) (by norm_num : 0 < (1:ℝ)/20)]
    with z h₁ h₂ h₃ h₄ x sx L inst hL hS
  intro K H _ _ j N ψ F V u w X P Y Q hψ hn hk hq hF hQ hV hV' hV₁ hT₀ hu hw hends hu' hw'
    σ U₀ f g T hZ hh ha hf hv hi hb' hl
  obtain ⟨G,hg₁,hg₂⟩ := h₁ x sx L hL hS j hψ hn hk hq hF hQ hV hV' hV₁ hT₀ hu hw hends hu' hw'
  have hd' : δ*Ascent.width x z ≤ 1/20 := by
    have hw := sx.gain₂ hδ.le h₃ (by decide : 0 < 100)
    simp only [pow_zero,mul_one] at hw
    exact le_trans (mul_le_mul_of_nonneg_left
      (div_le_self (sq_nonneg x) (one_le_pow₀ sx.one)) hδ.le) hw
  have hd₀ : Ascent.inner x z ≤ 1/20 := by
    simpa only [Ascent.inner,one_mul] using sx.gain₂ zero_le_one h₄ (by decide : 22 < 100)
  have hlow := low sx hr hi hb' hl hZ hδ hd' hC' hC₄ (h₂ x sx) hh ha hf hψ hn g
  exact add_cost sx hr hc hA hb he he' hd₀ ht (mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _) hv hg₁ hlow hg₂

end Conduit
end Moat
