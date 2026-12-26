module

public import Moat.FringePay

/-! # Uniform removal of the high tails and endpoint errors
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Fringe
open Moat.Chords Moat.Mirror Moat.Spectral
variable {L N : ℕ} [NeZero L] {k q p : Site L} {Z S R : Finset (Site L)}
    {x z α t u a b r d A M C : ℝ} {ψ : Wave (Site L)} {f g : Site L → ℝ}

variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    {W : Site L → J → ℝ} {T : Site L → J → Op I (Site L)}
    {σ : Repulsion}

variable {B D β ε δ ρ : ℝ}

open Moat.Belt Moat.Ascent


def middle (x z ε β : ℝ) := center (L:=L) (count ε z) ε (Ascent.inner x z) β

theorem uniform (hC : 0 < C) (hA : 0 ≤ A) (hB : 0 < B) (ht : 0 < t)
    (hr : 1 < r) (hα : 0 < α) (he : 0 < ε) (he' : ε ≤ 1)
    (hβ : 0 < β) (hβ' : β ≤ 1) :
    ∃ ρ : ℝ, 1 ≤ ρ ∧ ∀ a b : ℝ, 0 < a → a ≤ b → ∀ᶠ z : ℝ in atTop, ∀ x, Zone x z →
      ∀ (L : ℕ) [NeZero L], 1 ≤ a*x^2*z^2 * L →
      ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
      {N : ℕ} {ψ : Wave (Site L)} {T : Site L → J → Op I (Site L)}
      {W : Site L → J → ℝ}, State .hard N ψ →
      (N:ℝ) ≤ C*x^4*volume L → kinetic ψ ≤ C*x^10/z^2 * volume L →
      (∀ y j, idle r (T y j)) →
      (∀ y v, ∑ j, ‖T y j v‖^2 ≤ B/(x^2*z^2)*‖v‖^2) →
      (∀ p, ∑ j, W p j ^ 2 ≤ A) →
      (∀ p, W p ≠ 0 → Origin α (b*x^2*z^2) p) →
      let m := middle (L:=L) x z ε β
      let U := Trio.smooth (Belt.patch L a x z) W
      |Orbit.test r U T (rank m m) ψ +
        Orbit.test r U T (mask (count ε z) ε (Ascent.inner x z) β ρ) ψ| ≤ t*x^4*volume L := by
  obtain ⟨ρ,hρ,hp⟩ := Fringe.choose he (C:=rate α A B * C) (by rw [rate];positivity) ht β
  refine ⟨ρ,hρ,fun a b ha hab => ?_⟩
  filter_upwards [hp,eventually_price (a:=1) (by positivity : 0 < (2*a)^2),
    eventually_price (a:=2048*C) (by positivity : 0 < a^2),
    eventually_price (a:=8) hβ,eventually_ge_atTop (b*ρ),
    eventually_price (a:=1) (by norm_num : 0 < (1:ℝ)/20)] with z hw h₁ h₂ h₃ h₄ h₅ x s L inst hL
  intro I J _ _ _ N ψ T W hψ hn hE hi hT hW ho
  have hx := s.pos
  have hz := s.zpos
  have hv := volume_pos L
  have hd : Ascent.inner x z ≤ 1/20 := by
    simpa only [one_mul,Ascent.inner] using s.gain₂ zero_le_one h₅ (by decide : 22 < 100)
  have hb := ha.trans_le hab
  have hab' : a*x^2*z^2 ≤ b*x^2*z^2 := by gcongr
  have hδ : b*x^2*z^2*ρ ≤ Ascent.inner x z := by
    have hh := h₄.trans (le_self_pow₀ s.one (by decide : 20 ≠ 0))
    rw [Ascent.inner]
    linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ x^2*z^2)]
  have ha' := hab'.trans ((le_mul_of_one_le_right (by positivity) hρ).trans (hδ.trans hd))
  have hw' : (N:ℝ) + kinetic ψ/(2*(b*x^2*z^2))^2 ≤ (Belt.patch L a x z).card := by
    refine le_trans ?_ (capacity s ha hC h₁ h₂ ha' hn hE)
    have hk := kinetic_nonneg ψ
    gcongr
  obtain ⟨hB₁,hB₂⟩ := Cloud.part_bound (L:=L) (by positivity) ha'
  exact Fringe.small (Z:=Belt.patch L a x z) s hC hA hB ht hr hα hψ hi hT hW ho
    (by positivity) (hL.trans (mul_le_mul_of_nonneg_right hab' (Nat.cast_nonneg _)))
    (lt_of_lt_of_le (by positivity) hB₁) (fun _ h => (mem_filter.mp (hB₂ h)).2.trans hab')
    hw' hE he he' (hd:=rfl) hd hβ hβ'
    (s.gain₂ (by norm_num) h₃ (by decide : 22 < 100)) hρ hδ hw

end Fringe
end Moat
