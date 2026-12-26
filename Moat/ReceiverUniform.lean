module

public import Moat.ReceiverRay
public import Moat.ReceiverSum

/-! # Simultaneous explicit tests with the two radial costs sharing one budget
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Receiver
open Moat.Dual Moat.LocalTest Moat.Guard Moat.Mirror
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {X I K H : Type} [Fintype X] [Fintype I] [Fintype K] [Fintype H]
    {a b c d t r s : ℝ}
open Moat.Chords Moat.Spectral
variable [Nonempty I] {δ D : ℝ} {i j : I} {k y : Site L}
    {f : Site L → ℝ} {p : K → Site L → ℝ} {q : J → Site L → ℝ}
    {B : K → H → Site L → ℝ} {Q : J → Site L → ℝ}
variable {E : Type} [Fintype E]
    {e : E → Site L → ℝ} {o : I} {U : Mirror.Test I L}
variable {l : I} {x z : ℝ}
open Moat.Ascent
variable {A C Y P R α η β γ ε ρ : ℝ}
    {u : Bool → K → Site L → ℝ} {w : Bool → H → Site L → ℝ}
    {W : Site L → Bool × K × H → ℝ}
    {T : Site L → (Bool × K) × H → Op I (Site L)}
    {F : Bool → H → Site L → ℝ} {V : Site L → Bool × K → Op I (Site L)}
open Moat.Patchwork
variable {ψ : Wave (Site L)} {N : ℕ}
variable {p₀ : Bool × K → Site L → ℝ} {g D₁ D₂ : ℝ}
open Moat.Valve
variable {f₁ : K → Site L → ℝ} {f₂ : H → Site L → ℝ}
variable {W₀ : Mirror.Test I L}
variable {hx : 0 < x^4} {hg : 0 < g}
open Moat.Cloud
variable {Z : Finset (Site L)} {m v : Site L → ℝ} {U₀ : Bool → Site L → ℝ}

theorem filtered
    (I : Type) [Fintype I] [Nonempty I] (hα : 0 < α) (hc : 1 < c) (hA : 1 ≤ A)
    (hb : 0 ≤ b) (hC : 2 ≤ C) (hC₁ : A*π ≤ C) (hC₂ : c/(2*π*α) ≤ C)
    (hC₃ : factor I r b ≤ C) (hD : 0 ≤ D) (hR : 1 ≤ R) (hd : 0 < d)
    (he : 0 < ε) (he' : ε ≤ 1) (hβ : 0 < β) (hβ' : β ≤ 1)
    (hr : 1 < r) (ht : 0 < t) (hδ : 0 < δ) (hC₄ : b ≤ C^2) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ z : ℝ in atTop, ∀ x, Zone x z → ∀ (L : ℕ) [NeZero L],
      1 ≤ x^3/z * L → Atlas.step L ≤ η * Ascent.inner x z →
      ∀ {K H E : Type} [Fintype K] [Fintype H] [Fintype E]
      (i o j l : I) {N : ℕ} {ψ : Wave (Site L)}
      {p₀ : Bool × K → Site L → ℝ} {e : E → Site L → ℝ} {F : Bool → H → Site L → ℝ}
      {f : Site L → ℝ} {u : Bool → K → Site L → ℝ} {w : Bool → H → Site L → ℝ}
      {g m X P Y Q : ℝ} (hx : 0 < x^4) (hg : 0 < g),
      State .hard N ψ → (N:ℝ) ≤ 2*x^4*volume L → kinetic ψ ≤ C*x^10/z^2*volume L →
      inside (Ascent.inner x z) p₀ → inside (Ascent.inner x z) e →
      (∀ v, inside (Ascent.inner x z) (F v)) → (∀ k, Ascent.inner x z ≤ height k → f k = 0) →
      (∀ v, ∑ j, area (F v j) ≤ b*Ascent.width x z*volume L) →
      (∀ v q, ∑ j, F v j q ^ 2 ≤ C/2) → fee I r * (area f/volume L) ≤ g →
      (∀ v, Packet (d*x^2*z^2) m X P D (u v)) → (∀ v, Packet (d*x^2*z^2) m Y Q D (w v)) →
      Ends α η A u w → d*x^2*z^2 ≤ m → m ≤ R^2*(d*x^2*z^2) →
      (∀ v, inside (d*x^2*z^2) (u v)) → (∀ v, inside (d*x^2*z^2) (w v)) →
      Palette i o j l → disjoint p₀ →
      ∀ (σ : Site L → ℝ) (U₀ : Bool → Site L → ℝ) (m₀ v : Site L → ℝ),
      Sieve.Bounded σ → (∀ i k, |U₀ i k| ≤ C/Ascent.width x z) →
      (∀ i, area (U₀ i) ≤ b*volume L/Ascent.width x z) → (∀ q, |m₀ q| ≤ 1) →
      (∀ k, v k ≠ 0 → height k < Ascent.inner x z ∧ |v k| ≤ height k ∧ height k^2 ≤ β^2) →
      let V := bank r x z i o j l p₀ e F f hx hg
      let A₀ := prime r x z i o j l p₀ e F f hx hg
      let M := Sieve.near σ r (Ray.offset L δ x z) v m₀ U₀ A₀ ψ
      Ascent.width x z*(|M|+max (|2*line r F V u w ψ|-t*x^4*volume L) 0)^2 ≤
        (rate r ε c A b*outlay x z p₀ e F ψ + 2*t*volume L)*Truncated.band (β^2) ψ := by
  have hC₀ : (1:ℝ) ≤ C := by linarith only [hC]
  have hC' := zero_lt_one.trans_le hC₀
  obtain ⟨η,hη,hp'⟩ := joint I hα hc (zero_le_one.trans hA) hb hC₀ hC₁ hC₂ hC₃ hD hR hd
    he he' hβ hβ' hr ht
  refine ⟨η,hη,?_⟩
  filter_upwards [hp',Ray.eventually_small Bool (4000000*1) C δ ht,
    eventually_price (a:=δ) (by norm_num : 0 < (1:ℝ)/20)]
    with z h₁ h₂ h₃ x sx L inst hL hS
  intro K H E _ _ _ i o j l N ψ p₀ e F f u w g m X P Y Q hx hg
    hψ hn hk hp he₀ hq₀ hf hF hQ hseed hu hw hends hm hm' hu' hw'
    h hsplit σ U₀ m₀ v hZ hh ha hmm hv
  have hz := sx.zpos
  have hx' := sx.pos
  have hvol := volume_pos L
  have hn' : (N:ℝ) ≤ C*x^4*volume L := hn.trans (by gcongr)
  have hd' : δ*Ascent.width x z ≤ 1/20 := by
    have hw := sx.gain₂ hδ.le h₃ (by decide : 0 < 100)
    simp only [pow_zero,mul_one] at hw
    exact le_trans (mul_le_mul_of_nonneg_left
      (div_le_self (sq_nonneg x) (one_le_pow₀ sx.one)) hδ.le) hw
  have hlow := first_sieve sx hr h hC' hC₄ hsplit hseed e F hx hg hZ hδ hd' (h₂ x sx) hh ha hmm hψ hn v
  have hq : 0 ≤ Ray.quota r (prime r x z i o j l p₀ e F f hx hg) ψ :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hband : 0 ≤ Truncated.band (β^2) ψ :=
    sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hj := h₁ x sx L hL hS i o j l hx hg hψ hn' hk hp he₀ hq₀ hf hF hQ hseed
    hu hw hends hm hm' hu' hw' v _ (r*(b*Ray.quota r (prime r x z i o j l p₀ e F f hx hg) ψ) + t*volume L)
      hv (by positivity) hlow
  exact hj.trans (mul_le_mul_of_nonneg_right
    (outlay_bound hr he hc hA hb h hseed p₀ e F hx hg z t hψ.unit) hband)

theorem uniform
    (I : Type) [Fintype I] [Nonempty I] (hα : 0 < α) (hc : 1 < c) (hA : 1 ≤ A)
    (hb : 0 ≤ b) (hC : 2 ≤ C) (hC₁ : A*π ≤ C) (hC₂ : c/(2*π*α) ≤ C)
    (hC₃ : factor I r b ≤ C) (hD : 0 ≤ D) (hR : 1 ≤ R) (hd : 0 < d)
    (he : 0 < ε) (he' : ε ≤ 1) (hβ : 0 < β) (hβ' : β ≤ 1)
    (hr : 1 < r) (ht : 0 < t) (hδ : 0 < δ) (hC₄ : b ≤ C^2) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ z : ℝ in atTop, ∀ x, Zone x z → ∀ (L : ℕ) [NeZero L],
      1 ≤ x^3/z * L → Atlas.step L ≤ η * Ascent.inner x z →
      ∀ {K H E : Type} [Fintype K] [Fintype H] [Fintype E]
      (i o j l : I) {N : ℕ} {ψ : Wave (Site L)}
      {p₀ : Bool × K → Site L → ℝ} {e : E → Site L → ℝ} {F : Bool → H → Site L → ℝ}
      {f : Site L → ℝ} {u : Bool → K → Site L → ℝ} {w : Bool → H → Site L → ℝ}
      {g m X P Y Q : ℝ} (hx : 0 < x^4) (hg : 0 < g),
      State .hard N ψ → (N:ℝ) ≤ 2*x^4*volume L → kinetic ψ ≤ C*x^10/z^2*volume L →
      inside (Ascent.inner x z) p₀ → inside (Ascent.inner x z) e →
      (∀ v, inside (Ascent.inner x z) (F v)) → (∀ k, Ascent.inner x z ≤ height k → f k = 0) →
      (∀ v, ∑ j, area (F v j) ≤ b*Ascent.width x z*volume L) →
      (∀ v q, ∑ j, F v j q ^ 2 ≤ C/2) → fee I r * (area f/volume L) ≤ g →
      (∀ v, Packet (d*x^2*z^2) m X P D (u v)) → (∀ v, Packet (d*x^2*z^2) m Y Q D (w v)) →
      Ends α η A u w → d*x^2*z^2 ≤ m → m ≤ R^2*(d*x^2*z^2) →
      (∀ v, inside (d*x^2*z^2) (u v)) → (∀ v, inside (d*x^2*z^2) (w v)) →
      Palette i o j l → disjoint p₀ →
      ∀ (Z : Finset (Site L)) (s : ℝ) (U₀ : Bool → Site L → ℝ) (m₀ v : Site L → ℝ),
      Admissible s Z → (∀ i k, |U₀ i k| ≤ C/Ascent.width x z) →
      (∀ i, area (U₀ i) ≤ b*volume L/Ascent.width x z) → (∀ q, |m₀ q| ≤ 1) →
      (∀ k, v k ≠ 0 → height k < Ascent.inner x z ∧ |v k| ≤ height k ∧ height k^2 ≤ β^2) →
      let V := bank r x z i o j l p₀ e F f hx hg
      let A₀ := prime r x z i o j l p₀ e F f hx hg
      let M := Ray.near Z s r (Ray.offset L δ x z) v m₀ U₀ A₀ ψ
      Ascent.width x z*(|M|+max (|2*line r F V u w ψ|-t*x^4*volume L) 0)^2 ≤
        (rate r ε c A b*outlay x z p₀ e F ψ + 2*t*volume L)*Truncated.band (β^2) ψ := by
  obtain ⟨η,hη,hh⟩ := filtered I hα hc hA hb hC hC₁ hC₂ hC₃ hD hR hd
    he he' hβ hβ' hr ht hδ hC₄
  refine ⟨η,hη,?_⟩
  filter_upwards [hh] with z h₁ x sx L inst hL hS
  intro K H E _ _ _ i o j l N ψ p₀ e F f u w g m X P Y Q hx hg
    hψ hn hk hp he₀ hq hf hF hQ hseed hu hw hends hm hm' hu' hw' h hsplit Z s U₀ m₀ v hZ
  exact h₁ x sx L hL hS i o j l hx hg hψ hn hk hp he₀ hq hf hF hQ hseed
    hu hw hends hm hm' hu' hw' h hsplit _ U₀ m₀ v (Sieve.screen hZ)

end Receiver
end Moat
