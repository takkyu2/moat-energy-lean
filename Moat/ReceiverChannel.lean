module

public import Moat.ReceiverInput
public import Moat.BeltCost

/-! # Uniform comparison and sharp high-channel cost for a guarded three-leg signal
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

theorem channel
    (I : Type) [Fintype I] [Nonempty I] (hα : 0 < α) (hc : 1 < c) (hA : 0 ≤ A)
    (hb : 0 ≤ b) (hC : 1 ≤ C) (hC₁ : A*π ≤ C) (hC₂ : c/(2*π*α) ≤ C)
    (hC₃ : factor I r b ≤ C) (hD : 0 ≤ D) (hR : 1 ≤ R) (hd : 0 < d)
    (he : 0 < ε) (he' : ε ≤ 1) (hβ : 0 < β) (hβ' : β ≤ 1)
    (hr : 1 < r) (ht : 0 < t) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ z : ℝ in atTop, ∀ x, Zone x z → ∀ (L : ℕ) [NeZero L],
      1 ≤ x^3/z * L → Atlas.step L ≤ η * Ascent.inner x z →
      ∀ {K H E : Type} [Fintype K] [Fintype H] [Fintype E]
      (i o j l : I) {N : ℕ} {ψ : Wave (Site L)}
      {p₀ : Bool × K → Site L → ℝ} {e : E → Site L → ℝ} {F : Bool → H → Site L → ℝ}
      {f : Site L → ℝ} {u : Bool → K → Site L → ℝ} {w : Bool → H → Site L → ℝ}
      {g m X P Y Q : ℝ} (hx : 0 < x^4) (hg : 0 < g),
      State .hard N ψ → (N:ℝ) ≤ C*x^4*volume L → kinetic ψ ≤ C*x^10/z^2*volume L →
      inside (Ascent.inner x z) p₀ → inside (Ascent.inner x z) e →
      (∀ v, inside (Ascent.inner x z) (F v)) → (∀ k, Ascent.inner x z ≤ height k → f k = 0) →
      (∀ v, ∑ j, area (F v j) ≤ b*Ascent.width x z*volume L) →
      (∀ v q, ∑ j, F v j q ^ 2 ≤ C/2) → fee I r * (area f/volume L) ≤ g →
      (∀ v, Packet (d*x^2*z^2) m X P D (u v)) → (∀ v, Packet (d*x^2*z^2) m Y Q D (w v)) →
      Ends α η A u w → d*x^2*z^2 ≤ m → m ≤ R^2*(d*x^2*z^2) →
      (∀ v, inside (d*x^2*z^2) (u v)) → (∀ v, inside (d*x^2*z^2) (w v)) →
      let V := bank r x z i o j l p₀ e F f hx hg
      let cost := r^2*(1+9*ε)*(c*A)*b*(x^4*Relay.energy r V ψ) + t*volume L
      ∃ G : ℝ, |2*line r F V u w ψ + G| ≤ t*x^4*volume L ∧
        Ascent.width x z*G^2 ≤ cost*Belt.load (Belt.count ε z) ε (Ascent.inner x z) β ψ := by
  have hC₀ := zero_lt_one.trans_le hC
  obtain ⟨ρ,a,hρ,ha,_,hp₀⟩ := Patchwork.uniform hC₀ hA hD (factor_pos I hr hb) hR ht hr
    hα he he' hβ hβ' hd
  obtain ⟨η,hη,hh₀⟩ := Belt.uniform hα hc hA hC₀ hC₁ hC₂ he he' hρ hr ha ht
  refine ⟨η,hη,?_⟩
  filter_upwards [hp₀,hh₀,eventually_price (a:=d) hη] with z h₁ h₂ h₃ x sx L inst hL hS
  intro K H E _ _ _ i o j l N ψ p₀ e F f u w g m X P Y Q hx hg
    hψ hn hk hp he₀ hq hf hF hQ hseed hu hw hends hm hm' hu' hw'
  let V := bank r x z i o j l p₀ e F f hx hg
  let T := Relay.privateList r j (byAxis K F) V
  let W := Patchwork.lift α (Patchwork.slope (d*x^2*z^2) X Y) (couple u w)
  have h₄ : d*x^2*z^2 ≤ η * Ascent.inner x z := by
    have hz := sx.zpos
    have h := h₃.trans (mul_le_mul_of_nonneg_left
      (le_self_pow₀ sx.one (by decide : 20 ≠ 0)) hη.le)
    rw [Ascent.inner]
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ x^2*z^2 by positivity)]
  have hW : Shear.Located α η (Ascent.inner x z) A (fold W) :=
    fold_located ((paired hu hw hends).located h₄)
  obtain ⟨hV,hV',hV₁,hT,hT₁,hT₂⟩ :=
    conform sx hr hb hC hC₃ i o j l hx hg hp he₀ hq hf hF hseed
  have hq' (v : Site L) : ∑ j, bothAxes F j v ^ 2 ≤ C :=
    (both_sum hQ v).trans_eq (by ring)
  have hh := h₂ x sx L hS (β:=β) (b:=b) (B:=byAxis K F) (V:=V) j rfl hW
    (by_common K F) hV (fun k => hF k.1) hV₁ hq' hψ hn hk
    (fun k => hq k.1) hV' hT₂
  refine ⟨_,?_,hh⟩
  have hv := h₁ x sx L hL (T:=flat T) hψ hn hk hT hT₁ hu hw hends hm hm'
  dsimp only at hv
  rw [fold_test] at hv
  rwa [physical hr j V F hu' hw'] at hv

end Receiver
end Moat
