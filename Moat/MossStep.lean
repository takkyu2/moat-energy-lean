module

public import Moat.MossRamp

/-! # Only one radius contributes to a nearest-neighbor difference
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Moss
open Moat.Graft Moat.Bath
variable {X : Type} [Fintype X] {V : Pair X} {T : Triple X}
    {B R : ℕ} [NeZero B] {x y : Site B} {t n a b d g h v : ℝ}


open Moat.Sprig Moat.Chords Moat.Aperture
variable {p q : Site B} {r s : ℝ} {i j N : ℕ}

def delta (x y p : Site B) (j : ℕ) := ramp j (reach y p) - ramp j (reach x p)

theorem zone (h : adjacent x y) (h₀ : delta x y p j ≠ 0) :
    scale j/2 < reach x p ∧ reach x p < 3*scale j := by
  have he := abs_le.mp (change_le h p)
  have hl := lower j
  constructor
  · by_contra! hr
    exact h₀ (by rw [delta,flat (by linarith),flat (by linarith),sub_self])
  by_contra! hr
  exact h₀ (by rw [delta,empty (by linarith),empty (by linarith),sub_self])

theorem unique (h : adjacent x y) (hi : delta x y p i ≠ 0) (hj : delta x y p j ≠ 0) :
    i = j := by
  have h₁ := zone h hi
  have h₂ := zone h hj
  rcases lt_trichotomy i j with he|he|he
  · linarith only [h₁,h₂,separated he,pos i]
  · exact he
  linarith only [h₁,h₂,separated he,pos j]

theorem squares (h : adjacent x y) (p : Site B) (N : ℕ) :
    (∑ j ∈ Finset.range N, delta x y p j)^2 = ∑ j ∈ Finset.range N, (delta x y p j)^2 := by
  rw [sq,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum,sum_eq_single_of_mem i hi,sq]
  intro j _ hji
  by_cases h₀ : delta x y p i = 0
  · rw [h₀,zero_mul]
  rw [show delta x y p j = 0 from by
    by_contra hn
    exact hji (unique h hn h₀),mul_zero]

theorem price (h : adjacent x y) (j : ℕ) :
    (∑ p, (delta x y p j)^2) ≤ 400000 := by
  have hs := pos j
  have he : (∑ p, (delta x y p j)^2) =
      ∑ p ∈ ball x (3*scale j), (delta x y p j)^2 := by
    symm
    refine sum_subset (subset_univ _) fun p _ hp => ?_
    have h₀ : delta x y p j = 0 := by
      by_contra hn
      exact hp (mem_filter.mpr ⟨mem_univ _,(zone h hn).2.le⟩)
    simp [h₀]
  rw [he]
  refine (sum_le_sum fun p _ => sq_le_sq.mpr
    ((change h p j).trans (le_abs_self _))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (count _ (by linarith only [lower j] : 1 ≤ 3*scale j))
    (sq_nonneg _)).trans ?_
  field_simp
  linarith

end Moss
end Moat
