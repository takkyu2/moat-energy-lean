module

public import Moat.CutbackScale

/-! # Energy estimate for the two pieces with prescribed final radial supports
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cutback
open Moat.Chords Moat.Patchwork
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
open Moat.Receiver Moat.Ascent Moat.Mirror Moat.Cloud Moat.Spectral
variable {α c b ε β δ R₁ R₂ D Λ B₀ : ℝ}

theorem compare {M V W x t y : ℝ}
    (h : |V-W| ≤ t*x^4*y) :
    max (|M+2*W|-3*t*x^4*y) 0 ≤ |M|+max (|2*V|-t*x^4*y) 0 := by
  have hi := le_max_left (|2*V|-t*x^4*y) 0
  have hs := (abs_sub_abs_le_abs_sub (2*W) (2*V))
  rw [←mul_sub,abs_mul 2 (W-V),abs_of_pos (by norm_num : (0:ℝ)<2),abs_sub_comm W V] at hs
  exact max_le (by linarith only [hi,hs,h,abs_add_le M (2*W)])
    (add_nonneg (abs_nonneg _) (le_max_right _ _))

theorem filtered
    (I : Type) [Fintype I] [Nonempty I] (hα : 0 < α) (hc : 1 < c) (hA : 1 ≤ A)
    (hb : 0 ≤ b) (hC : 2 ≤ C) (hC₁ : A*π ≤ C) (hC₂ : c/(2*π*α) ≤ C)
    (hC₃ : factor I r b ≤ C) (hD : 0 ≤ D) (hR : R₁ ≤ R₂) (hd : 0 < d) (hdr : d ≤ R₁)
    (he : 0 < ε) (he' : ε ≤ 1) (hβ : 0 < β) (hβ' : β ≤ 1)
    (hr : 1 < r) (ht : 0 < t) (hδ : 0 < δ) (hC₄ : b ≤ C^2)
    (hB : 1 ≤ B₀) (hΛ : B₀ ≤ Λ) (hs : price (factor I r b) (1+C) D R₁ R₂ Λ B₀ ≤ t) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ z : ℝ in atTop, ∀ x, Zone x z → ∀ (L : ℕ) [NeZero L],
      1 ≤ x^3/z * L → Atlas.step L ≤ η * Ascent.inner x z →
      ∀ {K H E : Type} [Fintype K] [Fintype H] [Fintype E]
      (i o j l : I) {N : ℕ} {ψ : Wave (Site L)}
      {p₀ : Bool × K → Site L → ℝ} {e : E → Site L → ℝ} {F : Bool → H → Site L → ℝ}
      {f : Site L → ℝ} {u : Bool → K → Site L → ℝ} {w : Bool → H → Site L → ℝ}
      {g X P Y Q : ℝ} (hx : 0 < x^4) (hg : 0 < g),
      State .hard N ψ → (N:ℝ) ≤ 2*x^4*volume L → kinetic ψ ≤ C*x^10/z^2*volume L →
      Receiver.inside (Ascent.inner x z) p₀ → Receiver.inside (Ascent.inner x z) e →
      (∀ v, Receiver.inside (Ascent.inner x z) (F v)) → (∀ k, Ascent.inner x z ≤ height k → f k = 0) →
      (∀ v, ∑ j, area (F v j) ≤ b*Ascent.width x z*volume L) →
      (∀ v q, ∑ j, F v j q ^ 2 ≤ C/2) → fee I r * (area f/volume L) ≤ g →
      (∀ v, Packet (d*x^2*z^2) (R₁*x^2*z^2) X P D (u v)) → (∀ v, Packet (d*x^2*z^2) (R₂*x^2*z^2) Y Q D (w v)) →
      Ends α η A u w →
      (∀ v, Receiver.inside (d*x^2*z^2) (u v)) → (∀ v, Receiver.inside (d*x^2*z^2) (w v)) →
      Palette i o j l → Receiver.disjoint p₀ →
      ∀ (σ : Site L → ℝ) (U₀ : Bool → Site L → ℝ) (m₀ v : Site L → ℝ),
      Sieve.Bounded σ → (∀ i k, |U₀ i k| ≤ C/Ascent.width x z) →
      (∀ i, area (U₀ i) ≤ b*volume L/Ascent.width x z) → (∀ q, |m₀ q| ≤ 1) →
      (∀ k, v k ≠ 0 → height k < Ascent.inner x z ∧ |v k| ≤ height k ∧ height k^2 ≤ β^2) →
      let V := bank r x z i o j l p₀ e F f hx hg
      let A₀ := prime r x z i o j l p₀ e F f hx hg
      let M := Sieve.near σ r (Ray.offset L δ x z) v m₀ U₀ A₀ ψ
      let S := 2*Receiver.line r F V (restrict (Λ*Ascent.width x z) u)
        (restrict (B₀*Ascent.width x z) w) ψ
      Ascent.width x z*(max (|M+S|-3*t*x^4*volume L) 0)^2 ≤
        (Receiver.rate r ε c A b*outlay x z p₀ e F ψ + 2*t*volume L)*Truncated.band (β^2) ψ := by
  let R := 1+R₂/d
  have h₀ := hd.trans_le hdr
  have h₂ := h₀.trans_le hR
  have hR' : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hb' : R₂ ≤ R^2*d := by
    apply (div_le_iff₀ hd).mp
    exact (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)).trans
      (le_self_pow₀ hR' (by decide))
  obtain ⟨η,hη,h₁⟩ := Receiver.filtered I hα hc hA hb hC hC₁ hC₂ hC₃ hD hR' hd
    he he' hβ hβ' hr ht hδ hC₄
  refine ⟨η,hη,?_⟩
  filter_upwards [h₁,eventually_price (a:=Λ) hd,
    eventually_price (a:=d) (by norm_num : 0 < (1:ℝ)/100)] with z hq' h₃ h₄ x sx L inst hL hS
  intro K H E _ _ _ i o j l N ψ p₀ e F f u w g X P Y Q hx hg
    hψ hn hk hp he₀ hq hf hF hQ hseed hu hw hends hu' hw'
    h hsplit σ U₀ m₀ v hZ hh ha hmm hv
  have hz := sx.zpos
  have hx' := sx.pos
  have hvol := volume_pos L
  have hC' : 0 < C := by linarith only [hC]
  have h₅ : d*x^2*z^2 ≤ 1/100 := by
    rw [mul_assoc]
    exact sx.gain₂ hd.le h₄ (by decide : 2 < 100)
  have hm : R₂*x^2*z^2 ≤ R^2*(d*x^2*z^2) := by
    linarith only [mul_le_mul_of_nonneg_right hb' (show 0 ≤ x^2*z^2 by positivity)]
  have hv' := hq' x sx L hL hS i o j l hx hg hψ hn hk hp he₀ hq hf hF hQ hseed
    (fun v => wider (hu v) (show R₁*x^2*z^2 ≤ R₂*x^2*z^2 by gcongr)) hw hends
    (by have := hdr.trans hR; gcongr) hm hu' hw' h hsplit σ U₀ m₀ v hZ hh ha hmm hv
  obtain ⟨_,_,_,hT,hT',_⟩ := conform sx hr hb (by linarith only [hC] : 1 ≤ C) hC₃
    i o j l hx hg hp he₀ hq hf hF hseed
  have hv₀ := reduce sx hr (factor_pos I hr hb) j hT hT' hψ hC'
    (hn.trans (by gcongr)) hk hu hw hu' hw' hB hΛ h₃ h₅ hL hd hdr hR
  have hl := hv₀.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs hx.le) hvol.le)
  exact le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_max_right _ _) (compare hl) _) sx.width_pos.le) hv'

theorem uniform
    (I : Type) [Fintype I] [Nonempty I] (hα : 0 < α) (hc : 1 < c) (hA : 1 ≤ A)
    (hb : 0 ≤ b) (hC : 2 ≤ C) (hC₁ : A*π ≤ C) (hC₂ : c/(2*π*α) ≤ C)
    (hC₃ : factor I r b ≤ C) (hD : 0 ≤ D) (hR : R₁ ≤ R₂) (hd : 0 < d) (hdr : d ≤ R₁)
    (he : 0 < ε) (he' : ε ≤ 1) (hβ : 0 < β) (hβ' : β ≤ 1)
    (hr : 1 < r) (ht : 0 < t) (hδ : 0 < δ) (hC₄ : b ≤ C^2)
    (hB : 1 ≤ B₀) (hΛ : B₀ ≤ Λ) (hs : price (factor I r b) (1+C) D R₁ R₂ Λ B₀ ≤ t) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ z : ℝ in atTop, ∀ x, Zone x z → ∀ (L : ℕ) [NeZero L],
      1 ≤ x^3/z * L → Atlas.step L ≤ η * Ascent.inner x z →
      ∀ {K H E : Type} [Fintype K] [Fintype H] [Fintype E]
      (i o j l : I) {N : ℕ} {ψ : Wave (Site L)}
      {p₀ : Bool × K → Site L → ℝ} {e : E → Site L → ℝ} {F : Bool → H → Site L → ℝ}
      {f : Site L → ℝ} {u : Bool → K → Site L → ℝ} {w : Bool → H → Site L → ℝ}
      {g X P Y Q : ℝ} (hx : 0 < x^4) (hg : 0 < g),
      State .hard N ψ → (N:ℝ) ≤ 2*x^4*volume L → kinetic ψ ≤ C*x^10/z^2*volume L →
      Receiver.inside (Ascent.inner x z) p₀ → Receiver.inside (Ascent.inner x z) e →
      (∀ v, Receiver.inside (Ascent.inner x z) (F v)) → (∀ k, Ascent.inner x z ≤ height k → f k = 0) →
      (∀ v, ∑ j, area (F v j) ≤ b*Ascent.width x z*volume L) →
      (∀ v q, ∑ j, F v j q ^ 2 ≤ C/2) → fee I r * (area f/volume L) ≤ g →
      (∀ v, Packet (d*x^2*z^2) (R₁*x^2*z^2) X P D (u v)) → (∀ v, Packet (d*x^2*z^2) (R₂*x^2*z^2) Y Q D (w v)) →
      Ends α η A u w →
      (∀ v, Receiver.inside (d*x^2*z^2) (u v)) → (∀ v, Receiver.inside (d*x^2*z^2) (w v)) →
      Palette i o j l → Receiver.disjoint p₀ →
      ∀ (Z : Finset (Site L)) (s : ℝ) (U₀ : Bool → Site L → ℝ) (m₀ v : Site L → ℝ),
      Admissible s Z → (∀ i k, |U₀ i k| ≤ C/Ascent.width x z) →
      (∀ i, area (U₀ i) ≤ b*volume L/Ascent.width x z) → (∀ q, |m₀ q| ≤ 1) →
      (∀ k, v k ≠ 0 → height k < Ascent.inner x z ∧ |v k| ≤ height k ∧ height k^2 ≤ β^2) →
      let V := bank r x z i o j l p₀ e F f hx hg
      let A₀ := prime r x z i o j l p₀ e F f hx hg
      let M := Ray.near Z s r (Ray.offset L δ x z) v m₀ U₀ A₀ ψ
      let S := 2*Receiver.line r F V (restrict (Λ*Ascent.width x z) u)
        (restrict (B₀*Ascent.width x z) w) ψ
      Ascent.width x z*(max (|M+S|-3*t*x^4*volume L) 0)^2 ≤
        (Receiver.rate r ε c A b*outlay x z p₀ e F ψ + 2*t*volume L)*Truncated.band (β^2) ψ := by
  obtain ⟨η,hη,hh⟩ := filtered I hα hc hA hb hC hC₁ hC₂ hC₃ hD hR hd hdr
    he he' hβ hβ' hr ht hδ hC₄ hB hΛ hs
  refine ⟨η,hη,?_⟩
  filter_upwards [hh] with z h₁ x sx L inst hL hS
  intro K H E _ _ _ i o j l N ψ p₀ e F f u w g X P Y Q hx hg
    hψ hn hk hp he₀ hq hf hF hQ hseed hu hw hends hu' hw' h hsplit Z s U₀ m₀ v hZ
  exact h₁ x sx L hL hS i o j l hx hg hψ hn hk hp he₀ hq hf hF hQ hseed
    hu hw hends hu' hw' h hsplit _ U₀ m₀ v (Sieve.screen hZ)

end Cutback
end Moat
