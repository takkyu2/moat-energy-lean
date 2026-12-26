module

public import Moat.FringeScale

/-! # The cost of the discarded part on a low-energy state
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


theorem final_cost (s : Zone x z) (hC : 0 < C)
    (hA : 0 ≤ A) (hB : 0 < B) (ht : 0 < t) (hP : 0 ≤ d)
    (hw : d * (rate α A B * C) ≤ t^2*z^4)
    (hE : kinetic ψ ≤ C*x^10/z^2 * volume L)
    (h : b^2 ≤ d * (rate α A (B/(x^2*z^2))*volume L) * kinetic ψ) :
    |b| ≤ t*x^4*volume L := by
  have hv := volume_pos L
  have hx := s.pos
  have hz := s.zpos
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  unfold rate at h hw
  refine h.trans ((mul_le_mul_of_nonneg_left hE (by positivity)).trans ?_)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hw
    (by positivity : 0 ≤ x^8*volume L^2/z^4)).trans_eq ?_)
  · field_simp
  field_simp

theorem small (s : Zone x z) (hC : 0 < C) (hA : 0 ≤ A) (hB : 0 < B) (ht : 0 < t)
    (hr : 1 < r) (hα : 0 < α) (hψ : State .hard N ψ)
    (hi : ∀ y j, idle r (T y j))
    (hT : ∀ y v, ∑ j, ‖T y j v‖^2 ≤ B/(x^2*z^2)*‖v‖^2)
    (hW : ∀ p, ∑ j, W p j ^ 2 ≤ A)
    (ho : ∀ p, W p ≠ 0 → Origin α a p)
    (ha : 0 < a) (hL : 1 ≤ a * L)
    (hz : 0 < (Z.card:ℝ)) (hZ : ∀ z ∈ Z, gap z 0 ≤ a)
    (hN : (N:ℝ) + kinetic ψ/(2*a)^2 ≤ Z.card)
    (hE : kinetic ψ ≤ C*x^10/z^2 * volume L)
    (he : 0 < ε) (he' : ε ≤ 1) (hd : δ = Ascent.inner x z) (hd' : δ ≤ 1/20)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hδ : 8*δ ≤ β) (hρ : 1 ≤ ρ) (ha' : a*ρ ≤ δ)
    (hp : price (count ε z) ε β ρ * (rate α A B * C) ≤ t^2*z^4) :
    let m := center (L:=L) (count ε z) ε δ β
    |Orbit.test r (Trio.smooth Z W) T (rank m m) ψ +
      Orbit.test r (Trio.smooth Z W) T (mask (count ε z) ε δ β ρ) ψ| ≤ t*x^4*volume L := by
  intro m
  subst δ
  have hx := s.pos
  have hz' := s.zpos
  have hv := volume_pos L
  have hr' := zero_lt_one.trans_le hρ
  have hi' := absorb hr hα hψ hi (by positivity) hT hA hW ho ha hL hz hZ hN
  exact final_cost s hC hA hB ht (by rw [price];positivity) hp hE
    (remainder hi' (by rw [rate];positivity) (Orbit.symmetric _ _ _ _) (killed hψ.fits ..)
      he he' (Shear.inner_pos s) hd' hβ hβ' hδ (reaches s he he') hρ ha ha')

end Fringe
end Moat
