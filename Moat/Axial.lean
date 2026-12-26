module

public import Moat.EdgeSend

/-! # Translated tight frame for the endpoint masks
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Axial
open Moat.Chords Moat.Cloud Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
variable {Z Y W : Finset (Site L)} {s ε b : ℝ} {n : ℕ}
open Moat.Pane
variable {x y z i j : Site L} {f g : Site L → ℝ} {X P H : ℝ}

def normSq (Z : Finset (Site L)) := area (Pane.kernel Z)

def entry (Z : Finset (Site L)) (i k : Site L) :=
  (√(normSq Z))⁻¹ * Pane.kernel Z (k-i)

theorem upper (h : Frame r Z) : normSq Z ≤ (Z.card:ℝ) :=
  Plateau.soft_norm h.pos 3

theorem lower (h : Frame r Z) : (Z.card:ℝ) ≤ 4000000*normSq Z := by
  let F := fun i => Pane.kernel Z (0-i)
  let S := univ.filter (fun i => F i ≠ 0)
  have ha : ∑ i ∈ S, F i = (Z.card:ℝ) := by
    rw [sum_subset (subset_univ S) (by intro i _ hi;simpa [S] using hi)]
    exact ((Equiv.subLeft 0).sum_comp (Pane.kernel Z)).trans (Screen.soft_total h.pos 3)
  have hb : ∑ i ∈ S, F i ^ 2 ≤ normSq Z :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => sq_nonneg _)).trans_eq
      ((Equiv.subLeft 0).sum_comp (fun i => Pane.kernel Z i ^ 2))
  have ht : (S.card:ℝ) ≤ 4000000 * Z.card := h.count 0
  have he := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) F
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,ha] at he
  apply le_of_mul_le_mul_left _ h.pos
  rw [←sq]
  exact he.trans ((mul_le_mul ht hb (sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity)).trans_eq (by ring))

theorem pos (h : Frame r Z) : 0 < normSq Z := by
  linarith only [lower h,h.pos]

theorem exact_sum (h : Frame r Z) (k : Site L) :
    ∑ i, (entry Z i k)^2 = 1 := by
  simp only [entry,mul_pow,inv_pow,sq_sqrt (pos h).le,←mul_sum]
  have ht : ∑ i, (Pane.kernel Z (k-i))^2 = normSq Z :=
    (Equiv.subLeft k).sum_comp (fun i => Pane.kernel Z i ^ 2)
  rw [ht,inv_mul_cancel₀ (pos h).ne']

theorem entry_pos (Z : Finset (Site L)) (i k : Site L) : 0 ≤ entry Z i k :=
  mul_nonneg (by positivity) (soften_unit Z (base_unit Z) 3 (k-i)).1

theorem live (h : Frame r Z) (hk : entry Z i k ≠ 0) : gap k i ≤ 14*r :=
  h.live (right_ne_zero_of_mul hk)

end Axial
end Moat
