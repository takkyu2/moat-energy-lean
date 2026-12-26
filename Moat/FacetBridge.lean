module

public import Moat.FacetFlat

/-! # Adjacent isotropic comparisons for the far group
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Facet

open Moat.Chords Moat.Side Moat.Window Moat.Spectral Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {k l q P : Site L} {t σ d u v D p : ℝ}
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R B : Finset (Site L)}
    {a b e r h : ℝ}
local notation "𝑉" => volume L
variable {M : Family L (CenterIndex d) (CenterIndex d)}
variable {w : ℝ} {i j : CenterIndex d} {k' l' : Site L}

omit [NeZero L] in
theorem clip_sub {I J : Type} (A : I → J → Prop) (W U : VectorMask L I J) :
    clip A (W-U) = clip A W - clip A U := by
  funext i j k q
  by_cases h : A i j <;> simp [clip,h]

theorem shift (f : Scales σ d p b) (hψ : State rep N ψ) (hM : Free M)
    (ht : 0 < t) (hL : 1 ≤ t*L) (hr : 0 < r) (hrt : r ≤ t)
    (hz : Padded r Z) (hy : Sized a Y) (ha : a ≤ 4*r) :
    Charged (bundle ψ (keep M (far p))
      (smear Z (liftedMask L σ d - smear Y (liftedMask L σ d)))) ψ
      (shell L t) (wide L N d p t) := by
  refine flat f hψ hM ht hL hr hrt hz _ fun l _ q _ => ?_
  rw [clip_sub,clip_smear]
  exact vector_average hy.1 _ l q _ fun z h =>
    translation f hr l q ⟨(hy.2.1 z h).1.trans ha,(hy.2.1 z h).2.trans ha⟩

theorem next (f : Scales σ d p b) (hψ : State rep N ψ) (hM : Free M)
    (ht : 0 < t) (hL : 1 ≤ t*L) (hr : 0 < r)
    (hra : r ≤ a) (hat : a ≤ t) (ha : a ≤ 4*r) (hz : Padded r Z) (hy : Padded a Y) :
    Charged (bundle ψ (keep M (far p))
      (smear Y (liftedMask L σ d) - smear Z (liftedMask L σ d))) ψ
      (shell L t) (2*wide L N d p t) := by
  rw [smear_difference,two_mul]
  exact (shift f hψ hM ht hL (hr.trans_le hra) hat hy hz.1 (by linarith)).subtract
    (shift f hψ hM ht hL hr (hra.trans hat) hz hy.1 ha)

theorem telescope (f : Scales σ d p b) (hψ : State rep N ψ) (hM : Free M)
    (ht : 0 < t) (ht' : t ≤ 12) (hL : 1 ≤ t*L) (hh : 0 < h) (hz : Padded h Z)
    (j : ℕ) (hj : 4^j*h ≤ t) (hy : Padded (4^j*h) Y) :
    Charged (bundle ψ (keep M (far p))
      (smear Y (liftedMask L σ d) - smear Z (liftedMask L σ d))) ψ
      (shell L t) (2*(j+1)*wide L N d p t) := by
  induction j generalizing Y with
  | zero =>
    rw [pow_zero,one_mul] at hj hy
    simpa using next f hψ hM ht hL hh le_rfl hj (by linarith) hz hy
  | succ j ih =>
    rw [pow_succ',mul_assoc] at hj hy
    have h₀ : 0 < 4^j*h := by positivity
    have h₁ : 4^j*h ≤ t := by linarith
    obtain ⟨X,hx⟩ := padded_exists (L:=L) h₀ (h₁.trans ht')
    have he := next f hψ hM ht hL h₀ (by linarith) hj le_rfl hx hy
    refine (he.gap (ih h₁ hx)).increase ?_
    push_cast
    exact le_of_eq (by ring)

end Facet
end Moat
