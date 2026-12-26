module

public import Moat.BeltDomain
public import Moat.BeltChannel
public import Moat.ShearRows

/-! # Combining the high-channel estimate with uniform finite-box geometry
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Belt
open Moat.Chords Moat.Ascent Moat.Trio
variable {L N : ℕ} [NeZero L] {i j : Fin N} {k q : Site L}
    {x z ε δ β R b C : ℝ}

open Moat.Relay Moat.Mirror Moat.Spectral
variable {I J K H : Type} [Fintype I] [Nonempty I] [Fintype J] [Fintype K] [Fintype H]
    {ψ : Wave (Site L)} {Z : Finset (Site L)} {V : Site L → K → Op I (Site L)}
    {B : K → J → Site L → ℝ} {Q : H → Site L → ℝ} {W : Site L → K × J → ℝ}
    {r c a t η α A : ℝ} {u : Repulsion}


theorem uniform
    (hα : 0 < α) (hc : 1 < c) (hA : 0 ≤ A)
    (hC : 0 < C) (hC₁ : A*π ≤ C) (hC₂ : c/(2*π*α) ≤ C)
    (he : 0 < ε) (he' : ε ≤ 1) (hR : 1 ≤ R) (hr : 1 < r)
    (ha : 0 < a) (ht : 0 < t) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ z : ℝ in atTop, ∀ x, Zone x z → ∀ L [NeZero L],
      Atlas.step L ≤ η * Ascent.inner x z →
      ∀ {I J K H : Type} [Fintype I] [Nonempty I] [Fintype J] [Fintype K] [Fintype H]
      (i : I) {N : ℕ} {u : Repulsion} {ψ : Wave (Site L)}
      {V : Site L → K → Op I (Site L)} {B : K → J → Site L → ℝ}
      {Q : H → Site L → ℝ} {W : Site L → K × J → ℝ} {b δ β : ℝ},
      δ = Ascent.inner x z → Shear.Located α η δ A W →
      common B Q → (∀ y k, idle r (V y k)) →
      (∀ k, ∑ j, area (B k j) ≤ b * Ascent.width x z * volume L) →
      (∀ y v, ∑ k, ‖V y k v‖^2 ≤ C/x^4*‖v‖^2) →
      (∀ q, ∑ j, Q j q ^ 2 ≤ C) → State u N ψ →
      (N:ℝ) ≤ C*x^4*volume L → kinetic ψ ≤ C*x^10/z^2 * volume L →
      (∀ k j q, δ ≤ height q → B k j q = 0) → (∀ y k, restricted δ r (V y k)) →
      (∀ y v, ∑ j, ‖privateList r i B V y j v‖^2 ≤ C*z^10/x^2*‖v‖^2) →
      Ascent.width x z * amount z ε δ β R r (patch L a x z) i W B V ψ ^ 2 ≤
        (r^2*(1+9*ε)*(c*A)*b*(x^4*Relay.energy r V ψ) + t * volume L) *
          load (count ε z) ε δ β ψ := by
  obtain ⟨η,hη,hw⟩ := Shear.rows hα hc hA
  refine ⟨η,hη,?_⟩
  have ht' := half_pos ht
  filter_upwards [hw,tools he hC ha hη,
    Relay.eventually_small r (1+9*ε) (c*A) C ht',
    Orbit.eventually_small C (3*R) C ht'] with z hu hg hl hh x sx L inst hs
  intro I J K H _ _ _ _ _ i N u ψ V B Q W b δ β hd hW hQ hv hb hf hq hψ hn hE hB hV hT
  subst δ
  obtain ⟨hk,hd',hg'⟩ := hg x sx
  obtain ⟨hz,hZ,hg''⟩ := hg' L
  obtain ⟨h₁,h₂,h₃⟩ := hu x sx L hs _ W hW
  have hc' := zero_lt_one.trans hc
  have hv' := volume_pos L
  have hg₁ := channel (β:=β) sx hr i hQ hz hC (mul_nonneg hc'.le hA) he he' hR
    (fun P v h => h₃ P v (hg'' v h).2) hv hb hf hq hψ hn hE hB hV hT
    (fun P => (h₁ P).trans hC₁)
    (fun P h => (h₂ P h).trans (mul_le_mul_of_nonneg_right hC₂ (by positivity)))
    rfl hd' (fun v h => (hg'' v h).1) hZ hk
  refine hg₁.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right ?_ hv'.le)) ?_)
  · rw [expense]
    linarith only [hl x sx,hh]
  · exact Orbit.debit_nonneg (K:=Fin (count ε z)) (nonneg he (Shear.inner_pos sx) β)
      (fee ε (Ascent.inner x z)) ψ

end Belt
end Moat
