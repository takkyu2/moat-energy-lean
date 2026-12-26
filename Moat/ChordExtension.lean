module

public import Moat.ChordMetric

/-! # A common support bound for extending many components off the thin shell
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Chords

variable {L : ℕ} [NeZero L]

abbrev Two (L : ℕ) := Site L × Site L

def distanceTo (P : Site L) (z : Two L) := radius z.1 z.2 + gap P (z.1+z.2)

def best (P : Site L) :=
  Classical.choose (exists_min_image univ (distanceTo P) univ_nonempty)

def value (C : ℝ) (F : Site L → Site L → ℝ) (P : Site L) (z : Two L) :=
  F z.1 z.2 - C*(distanceTo P z + distanceTo P (best P))

def witness (C : ℝ) (F : Site L → Site L → ℝ) (P : Site L) :=
  Classical.choose (exists_max_image univ (value C F P) univ_nonempty)

def extend (C : ℝ) (F : Site L → Site L → ℝ) (P : Site L) :=
  max (value C F P (witness C F P)) 0

variable {C : ℝ} {F : Site L → Site L → ℝ}

def Compatible (C : ℝ) (F : Site L → Site L → ℝ) :=
  (∀ k l, 0 ≤ F k l) ∧ ∀ k l k' l', |F k l - F k' l'| ≤
    C * (radius k l + radius k' l' + gap (k+l) (k'+l'))

theorem best_le (P : Site L) (z : Two L) : distanceTo P (best P) ≤ distanceTo P z :=
  (Classical.choose_spec (exists_min_image univ (distanceTo P) univ_nonempty)).2 z (mem_univ _)

theorem extend_ge (C : ℝ) (F : Site L → Site L → ℝ)
    (P : Site L) (z : Two L) : value C F P z ≤ extend C F P :=
  ((Classical.choose_spec (exists_max_image univ (value C F P) univ_nonempty)).2
    z (mem_univ _)).trans (le_max_left ..)

omit [NeZero L] in
theorem distance_shift (P Q : Site L) (z : Two L) :
    distanceTo P z ≤ distanceTo Q z + gap P Q := by
  rw [distanceTo,distanceTo]
  linarith only [gap_tri P Q (z.1+z.2)]

theorem extend_increment (hc : 0 ≤ C) (F : Site L → Site L → ℝ)
    (P Q : Site L) : extend C F P - extend C F Q ≤ 2*C*gap P Q := by
  rw [extend,sub_le_iff_le_add',max_le_iff]
  refine ⟨?_,add_nonneg (le_max_right ..) (mul_nonneg (by positivity) (gap_nonneg ..))⟩
  let z := witness C F P
  have he := extend_ge C F Q z
  have ha := (best_le Q (best P)).trans (distance_shift Q P (best P))
  have hb := distance_shift Q P z
  rw [gap_comm Q P] at ha hb
  change value C F P z ≤ _
  unfold value at he ⊢
  linarith only [he,mul_le_mul_of_nonneg_left ha hc,mul_le_mul_of_nonneg_left hb hc]

theorem extend_lip (hc : 0 ≤ C) (F : Site L → Site L → ℝ) (P Q : Site L) :
    |extend C F P - extend C F Q| ≤ 2*C*gap P Q := by
  have hh := extend_increment hc F Q P
  rw [gap_comm] at hh
  exact abs_le.mpr ⟨by linarith only [hh],extend_increment hc F P Q⟩

theorem Compatible.upper (h : Compatible C F) (hc : 0 ≤ C)
    (P : Site L) (z : Two L) :
    extend C F P ≤ F z.1 z.2 + C*(distanceTo P z - distanceTo P (best P)) := by
  rw [extend,max_le_iff]
  refine ⟨?_,add_nonneg (h.1 ..) (mul_nonneg hc (sub_nonneg.mpr (best_le ..)))⟩
  let b := witness C F P
  change value C F P b ≤ _
  have he := (abs_le.mp (h.2 b.1 b.2 z.1 z.2)).2
  have hf := gap_tri (b.1+b.2) P (z.1+z.2)
  rw [gap_comm _ P] at hf
  unfold value distanceTo
  linarith only [he,mul_le_mul_of_nonneg_left hf hc]

theorem Compatible.support (h : Compatible C F) (hc : 0 ≤ C) (P : Site L) :
    0 ≤ extend C F P ∧ extend C F P ≤ F (best P).1 (best P).2 :=
  ⟨le_max_right ..,by simpa using h.upper hc P (best P)⟩

theorem Compatible.error (h : Compatible C F) (hc : 0 ≤ C) (k l : Site L) :
    |F k l - extend C F (k+l)| ≤ 2*C*radius k l := by
  have he := h.upper hc (k+l) (k,l)
  have hf := extend_ge C F (k+l) (k,l)
  have hg := best_le (k+l) (k,l)
  have hh : 0 ≤ distanceTo (k+l) (best (k+l)) :=
    add_nonneg (radius_nonneg ..) (gap_nonneg ..)
  have hm : distanceTo (k+l) (k,l) = radius k l := by simp [distanceTo,gap_zero]
  unfold value at hf
  rw [hm] at he hf hg
  dsimp only at he hf
  rw [abs_le]
  constructor <;> linarith only [he,hf,mul_le_mul_of_nonneg_left hg hc,mul_nonneg hc hh,
    mul_nonneg hc (radius_nonneg k l)]

omit [NeZero L] in
theorem gate_nonneg (σ d u : ℝ) (k : Site L) : 0 ≤ gate σ d u k := by
  unfold gate
  split
  · exact (Window.shape _).1
  · exact le_rfl

theorem pair_compatible {δ d σ u v : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hd : 0 < d)
    (hd' : d ≤ δ) (hσ : σ^2 = 1) (hu : Center δ d u) (hv : Center δ d v) :
    Compatible (L:=L) (lip d) (pair σ d u v) := by
  refine ⟨fun k l => ?_,all_chords hδ hδ' hd hd' hσ hu hv⟩
  exact div_nonneg (add_nonneg (mul_nonneg (gate_nonneg ..) (gate_nonneg ..))
    (mul_nonneg (gate_nonneg ..) (gate_nonneg ..))) (by norm_num)

end Chords
end Moat
