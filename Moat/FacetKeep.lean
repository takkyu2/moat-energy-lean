module

public import Moat.FacetGroup

/-! # Restriction of a detector family preserves the square-sum and commutation bounds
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

variable {I J : Type} [Fintype I] [Fintype J] {M : Family L I J}

def keep (M : Family L I J) (A : I → J → Prop) : Family L I J :=
  fun x i j => if A i j then M x i j else 0

def clip (A : I → J → Prop) (W : VectorMask L I J) : VectorMask L I J :=
  fun i j => if A i j then W i j else 0

theorem free (hM : Free M) (A : I → J → Prop) : Free (keep M A) := by
  constructor
  · intro x φ
    refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) (hM.1 x φ)
    by_cases ha : A i j
    · simp [keep,ha]
    simp [keep,ha]
  intro x i j f φ
  by_cases ha : A i j
  · simpa only [keep,ite_eq_left ha] using hM.2 x i j f φ
  simp [keep,ha]

omit [Fintype I] [Fintype J] in
theorem inactive (ψ : Wave (Site L)) (M : Family L I J) {A : I → J → Prop}
    {i : I} {j : J} (h : ¬ A i j) (k q : Site L) :
    Spectral.atom ψ (fun x => keep M A x i j) k q = 0 := by
  simp [Spectral.atom,keep,h]

theorem restrict (ψ : Wave (Site L)) (M : Family L I J)
    (A : I → J → Prop) (W : VectorMask L I J) :
    bundle ψ (keep M A) W = bundle ψ M (clip A W) := by
  funext k q
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : A i j
  · simp [keep,clip,h]
  simp [clip,h,inactive ψ M h]

omit [NeZero L] [Fintype I] [Fintype J] in
theorem clip_smear (A : I → J → Prop) (W : VectorMask L I J) (Z : Finset (Site L)) :
    clip A (smear Z W) = smear Z (clip A W) := by
  funext i j k q
  by_cases h : A i j <;> simp [clip,smear_value,h]

theorem on_box (ψ : Wave (Site L)) (M : Family L I J) (A : I → J → Prop)
    (W : VectorMask L I J) (Z : Finset (Site L)) :
    bundle ψ (keep M A) (smear Z W) = bundle ψ M (smear Z (clip A W)) := by
  rw [restrict,clip_smear]

theorem live {A : I → J → Prop} {W : VectorMask L I J}
    (h : bundle ψ (keep M A) W k q ≠ 0) : ∃ i j, A i j ∧ W i j k q ≠ 0 := by
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hi
  exact ⟨i,j,by_contra fun hn => right_ne_zero_of_mul hj (inactive ψ M hn k q),left_ne_zero_of_mul hj⟩

end Facet
end Moat
