module

public import Moat.OrbitSquares

/-! # Shell support and kinetic estimate for the input to the crossed form
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Orbit
open Moat.Trio Moat.Mirror Moat.Spectral
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    {U : Site L → J → ℝ} {T : Site L → J → Mirror.Op I (Site L)}
    {Z : Finset (Site L)} {ψ : Wave (Site L)} {ρ B f : Site L → ℝ}
    {r s d a b A M D δ : ℝ}

variable {K : Type} [Fintype K] {m n : K → Site L → ℝ} {c : K → ℝ}

variable {W : K → K → ℝ}

open Chords
variable {R : ℝ}


omit [NeZero L] in
theorem selected {i : K} {q : Site L} (h : take W c m i q ≠ 0) :
    ∃ j, W i j ≠ 0 ∧ m j q ≠ 0 := by
  by_contra! hf
  apply h
  refine sum_eq_zero fun j _ => ?_
  by_cases hj : W i j = 0
  · simp [slope,hj]
  · rw [hf j hj,mul_zero]

omit [Fintype K] in
theorem slope_bound (hb : ∀ i j, |W i j| ≤ 1) (hc : ∀ i, 0 < c i) (i j : K) :
    |slope W c i j| ≤ 2/c i := by
  have := hc i
  rw [slope,abs_mul,abs_of_pos (by positivity : 0 < 2*c i/(c i^2+c j^2))]
  refine (mul_le_of_le_one_left (by positivity) (hb i j)).trans ?_
  field_simp
  nlinarith only [sq_nonneg (c j)]

omit [NeZero L] in
theorem take_bound (hb : ∀ i j, |W i j| ≤ 1) (hc : ∀ i, 0 < c i)
    (hm : ∀ i k, 0 ≤ m i k) (ht : ∀ k, ∑ i, m i k ≤ 1) (i : K) (q : Site L) :
    |take W c m i q| ≤ 2/c i := by
  have := hc i
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_
    (mul_le_of_le_one_right (by positivity) (ht q)))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul,abs_of_nonneg (hm j q)]
  exact mul_le_mul_of_nonneg_right (slope_bound hb hc i j) (hm j q)

omit [NeZero L] in
theorem take_range (ha : ∀ i k, m i k ≠ 0 → δ ≤ height k)
    (hl : ∀ i j k, W i j ≠ 0 → m j k ≠ 0 → height k ≤ R*c i)
    {i : K} {q : Site L} (hq : take W c m i q ≠ 0) :
    δ ≤ height q ∧ height q ≤ R*c i := by
  obtain ⟨j,hj,hm⟩ := selected hq
  exact ⟨ha j q hm,hl i j q hj hm⟩

theorem take_mass (hb : ∀ i j, |W i j| ≤ 1) (hc : ∀ i, 0 < c i)
    (hm : ∀ i k, 0 ≤ m i k) (ht : ∀ k, ∑ i, m i k ≤ 1)
    (hδ : 0 < δ) (ha : ∀ i k, m i k ≠ 0 → δ ≤ height k)
    (i : K) (ψ : Wave (Site L)) :
    Spectral.mass ψ (take W c m i) ≤ 4 / (c i^2 * δ^2) * kinetic ψ := by
  rw [Spectral.mass,kinetic_eq,mul_sum]
  refine sum_le_sum fun q _ => ?_
  have := hc i
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  by_cases hq : take W c m i q = 0
  · rw [hq,zero_pow (by decide)]
    positivity
  obtain ⟨j,_,hj⟩ := selected hq
  rw [←sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (take_bound hb hc hm ht i q) 2).trans ?_
  have he := pow_le_pow_left₀ hδ.le (ha j q hj) 2
  rw [height,sq_abs] at he
  field_simp
  linarith only [he]

end Orbit
end Moat
