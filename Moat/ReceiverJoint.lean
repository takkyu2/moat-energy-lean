module

public import Moat.ReceiverChannel

/-! # Kinetic control for the low signal and the original three-leg signal together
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

theorem split (s₀ : Zone x z)
    (he : 0 < ε) (he' : ε ≤ 1) (hδ : Ascent.inner x z ≤ 1/20)
    {v : Site L → ℝ} {M P G cost S : ℝ} (hc : 0 ≤ cost)
    (hs : |S+G| ≤ t*x^4*volume L)
    (hG : Ascent.width x z*G^2 ≤ cost*Belt.load (Belt.count ε z) ε (Ascent.inner x z) β ψ)
    (hv : ∀ k, v k ≠ 0 → height k < Ascent.inner x z ∧ |v k| ≤ height k ∧ height k^2 ≤ β^2)
    (hp : 0 ≤ P) (hm : Ascent.width x z*M^2 ≤ P*Spectral.mass ψ v) :
    Ascent.width x z*(|M|+max (|S|-t*x^4*volume L) 0)^2 ≤
      (P+cost)*Truncated.band (β^2) ψ := by
  have ha : |S| ≤ |S+G|+|G| := by simpa using abs_sub (S+G) G
  have hb : max (|S|-t*x^4*volume L) 0 ≤ |G| := max_le (by linarith only [ha,hs]) (abs_nonneg _)
  refine le_trans ?_ (Belt.both he he' (Shear.inner_pos s₀) hδ s₀ le_rfl hv hp hc hm hG)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (le_max_right _ _))
      (add_le_add le_rfl hb) _) s₀.width_pos.le

theorem joint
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
      ∀ (v : Site L → ℝ) (M P : ℝ),
        (∀ k, v k ≠ 0 → height k < Ascent.inner x z ∧ |v k| ≤ height k ∧ height k^2 ≤ β^2) →
        0 ≤ P → Ascent.width x z*M^2 ≤ P*Spectral.mass ψ v →
        Ascent.width x z*(|M|+max (|2*line r F V u w ψ|-t*x^4*volume L) 0)^2 ≤
          (P+cost)*Truncated.band (β^2) ψ := by
  obtain ⟨η,hη,hch⟩ := channel I hα hc hA hb hC hC₁ hC₂ hC₃ hD hR hd he he' hβ hβ' hr ht
  refine ⟨η,hη,?_⟩
  filter_upwards [hch,eventually_price (a:=1) (by norm_num : 0 < (1:ℝ)/20)]
    with z h₁ h₂ x sx L inst hL hS
  intro K H E _ _ _ i o j l N ψ p₀ e F f u w g m X P Y Q hx hg
    hψ hn hk hp he₀ hq hf hF hQ hseed hu hw hends hm hm' hu' hw'
  obtain ⟨G,h₃,h₄⟩ := h₁ x sx L hL hS i o j l hx hg hψ hn hk hp he₀ hq hf hF hQ hseed
    hu hw hends hm hm' hu' hw'
  have hδ : Ascent.inner x z ≤ 1/20 := by
    simpa only [Ascent.inner,one_mul] using sx.gain₂ zero_le_one h₂ (by decide : 22 < 100)
  dsimp only
  intro v M P hv hP hM
  refine split sx he he' hδ ?_ h₃ h₄ hv hP hM
  have := volume_pos L
  have hv' : 0 ≤ Relay.energy r (bank r x z i o j l p₀ e F f hx hg) ψ :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  positivity

end Receiver
end Moat
