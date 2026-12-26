module

public import Moat.SpanDistance

/-! # An anisotropic extension with a common active pair for all vector components
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace SpanPair
open Moat.Chords Moat.Cloud Moat.Across Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {k l q v z : Site L}
    {Z Y : Finset (Site L)} {r d t A B : ℝ} {f g : Site L → ℝ}


open Moat.Track
variable {H : ℕ} {u : ℝ} {P i : Site L} {x y : Ix H}

open Moat.Opposite
variable {k' l' : Site L} {τ w a b : ℝ}


def costTo (τ : ℝ) (P : Site L) (z : Two L) := radius z.1 z.2 + dist τ P (z.1+z.2)

def closest (τ : ℝ) (P : Site L) :=
  Classical.choose (exists_min_image univ (costTo τ P) univ_nonempty)

def merit (τ : ℝ) (C : ℝ) (F : Site L → Site L → ℝ) (P : Site L) (z : Two L) :=
  F z.1 z.2 - C*(costTo τ P z + costTo τ P (closest τ P))

def winner (τ : ℝ) (C : ℝ) (F : Site L → Site L → ℝ) (P : Site L) :=
  Classical.choose (exists_max_image univ (merit τ C F P) univ_nonempty)

def prolong (τ : ℝ) (C : ℝ) (F : Site L → Site L → ℝ) (P : Site L) :=
  max (merit τ C F P (winner τ C F P)) 0

variable {C : ℝ} {F : Site L → Site L → ℝ}

def Consistent (τ : ℝ) (C : ℝ) (F : Site L → Site L → ℝ) :=
  (∀ k l, 0 ≤ F k l) ∧ ∀ k l k' l', |F k l - F k' l'| ≤
    C * (radius k l + radius k' l' + dist τ (k+l) (k'+l'))

theorem closest_le (τ : ℝ) (P : Site L) (z : Two L) : costTo τ P (closest τ P) ≤ costTo τ P z :=
  (Classical.choose_spec (exists_min_image univ (costTo τ P) univ_nonempty)).2 z (mem_univ _)

theorem prolong_ge (τ C : ℝ) (F : Site L → Site L → ℝ)
    (P : Site L) (z : Two L) : merit τ C F P z ≤ prolong τ C F P :=
  ((Classical.choose_spec (exists_max_image univ (merit τ C F P) univ_nonempty)).2
    z (mem_univ _)).trans (le_max_left ..)

omit [NeZero L] in
theorem distance_shift (hτ : 0 ≤ τ) (P Q : Site L) (z : Two L) :
    costTo τ P z ≤ costTo τ Q z + dist τ P Q := by
  rw [costTo,costTo]
  linarith only [dist_tri hτ P Q (z.1+z.2)]

theorem prolong_increment (hτ : 0 ≤ τ) (hc : 0 ≤ C) (F : Site L → Site L → ℝ)
    (P Q : Site L) : prolong τ C F P - prolong τ C F Q ≤ 2*C*dist τ P Q := by
  rw [prolong,sub_le_iff_le_add',max_le_iff]
  refine ⟨?_,add_nonneg (le_max_right ..) (mul_nonneg (by positivity) (dist_nonneg hτ ..))⟩
  let z := winner τ C F P
  have he := prolong_ge τ C F Q z
  have ha := (closest_le τ Q (closest τ P)).trans (distance_shift hτ Q P (closest τ P))
  have hb := distance_shift hτ Q P z
  rw [dist_comm τ Q P] at ha hb
  change merit τ C F P z ≤ _
  unfold merit at he ⊢
  linarith only [he,mul_le_mul_of_nonneg_left ha hc,mul_le_mul_of_nonneg_left hb hc]

theorem prolong_lip (hτ : 0 ≤ τ) (hc : 0 ≤ C) (F : Site L → Site L → ℝ) (P Q : Site L) :
    |prolong τ C F P - prolong τ C F Q| ≤ 2*C*dist τ P Q := by
  have hh := prolong_increment hτ hc F Q P
  rw [dist_comm τ] at hh
  exact abs_le.mpr ⟨by linarith only [hh],prolong_increment hτ hc F P Q⟩

theorem Consistent.upper (hτ : 0 ≤ τ) (h : Consistent τ C F) (hc : 0 ≤ C)
    (P : Site L) (z : Two L) :
    prolong τ C F P ≤ F z.1 z.2 + C*(costTo τ P z - costTo τ P (closest τ P)) := by
  rw [prolong,max_le_iff]
  refine ⟨?_,add_nonneg (h.1 ..) (mul_nonneg hc (sub_nonneg.mpr (closest_le ..)))⟩
  let b := winner τ C F P
  change merit τ C F P b ≤ _
  have he := (abs_le.mp (h.2 b.1 b.2 z.1 z.2)).2
  have hf := dist_tri hτ (b.1+b.2) P (z.1+z.2)
  rw [dist_comm τ _ P] at hf
  unfold merit costTo
  linarith only [he,mul_le_mul_of_nonneg_left hf hc]

theorem Consistent.support (hτ : 0 ≤ τ) (h : Consistent τ C F) (hc : 0 ≤ C) (P : Site L) :
    0 ≤ prolong τ C F P ∧ prolong τ C F P ≤ F (closest τ P).1 (closest τ P).2 :=
  ⟨le_max_right ..,by simpa using h.upper hτ hc P (closest τ P)⟩

theorem Consistent.error (hτ : 0 ≤ τ) (h : Consistent τ C F) (hc : 0 ≤ C) (k l : Site L) :
    |F k l - prolong τ C F (k+l)| ≤ 2*C*radius k l := by
  have he := h.upper hτ hc (k+l) (k,l)
  have hf := prolong_ge τ C F (k+l) (k,l)
  have hg := closest_le τ (k+l) (k,l)
  have hh : 0 ≤ costTo τ (k+l) (closest τ (k+l)) :=
    add_nonneg (radius_nonneg ..) (dist_nonneg hτ ..)
  have hm : costTo τ (k+l) (k,l) = radius k l := by simp [costTo,dist_zero]
  unfold merit at hf
  rw [hm] at he hf hg
  dsimp only at he hf
  rw [abs_le]
  constructor <;> linarith only [he,hf,mul_le_mul_of_nonneg_left hg hc,mul_nonneg hc hh,
    mul_nonneg hc (radius_nonneg k l)]

end SpanPair
end Moat
