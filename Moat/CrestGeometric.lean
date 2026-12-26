module

public import Moat.CrestNested

/-! # A convergent fourth-root series for all outer shells
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Crest
open Moat.Chords Moat.Side Moat.Window
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {t σ d u v D : ℝ}
open Moat.Spectral Moat.Localized Moat.Dual
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R : Finset (Site L)}
    {a b c e r h : ℝ}
theorem gain_start (hd : 0 < d) (hd' : d ≤ 1/1000) (ht : 0 < t) (hs : 100000000*t ≤ d^2) :
    gain d t = √d := by
  have h₀ : 10000*√t ≤ d := by
    apply le_of_sq_le_sq _ hd.le
    rw [mul_pow,sq_sqrt ht.le]
    linarith
  simp only [gain,broad,max_eq_left h₀,min_eq_right hd',factor,ite_eq_left hs]

theorem gain_bound (hd : 0 < d) (hd' : d ≤ 1/1000) (ht : 0 < t) :
    gain d t ≤ √d + 10000*√√t := by
  by_cases hs : 100000000*t ≤ d^2
  · rw [gain_start hd hd' ht hs]
    exact le_add_of_nonneg_right (by positivity)
  have he : d ≤ 10000*√t := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt ht.le]
    linarith
  rw [gain,broad,max_eq_right he]
  apply le_add_of_nonneg_of_le (sqrt_nonneg _)
  rcases le_total (10000*√t) (1/1000) with hh|hh
  · rw [min_eq_right hh,factor,ite_eq_left (by rw [mul_pow,sq_sqrt ht.le];norm_num)]
    rw [sqrt_le_iff,mul_pow,sq_sqrt (sqrt_nonneg _)]
    exact ⟨by positivity,by linarith only [sqrt_nonneg t]⟩
  have hf : factor (1/1000) t ≤ 1 := by
    unfold factor
    split
    · rw [sqrt_le_iff];norm_num
    exact le_rfl
  rw [min_eq_left hh]
  refine hf.trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (sqrt_nonneg _)]
  linarith

def credit (h : ℝ) (i : ℕ) := (5*i+20:ℝ)/√√(4^i*h)

theorem quarter (hh : 0 < h) (j : ℕ) :
    ∑ i ∈ range (j+1), (i+1:ℝ)/√√(4^i*h) ≤ 20/√√h := by
  have he (i : ℕ) : (i+1:ℝ)/√√(4^i*h) ≤ credit h i-credit h (i+1) := by
    have ht : 0 < 4^i*h := by positivity
    have h₂ : 4/3 ≤ √(2:ℝ) := by
      apply le_of_sq_le_sq _ (sqrt_nonneg _)
      rw [sq_sqrt (by norm_num)]
      norm_num
    rw [le_sub_iff_add_le,credit,credit,pow_succ',mul_assoc,sqrt_next ht,
      sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    push_cast
    field_simp
    linarith only [h₂,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) i),
      Nat.cast_nonneg (α:=ℝ) i]
  refine (sum_le_sum fun i _ => he i).trans ?_
  rw [sum_range_sub' (credit h)]
  refine (sub_le_self _ (by unfold credit;positivity)).trans_eq ?_
  simp [credit]

theorem series (hd : 0 < d) (hd' : d ≤ 1/1000) (hh : 0 < h) (j : ℕ) :
    ∑ i ∈ range (j+1), (i+1:ℝ)*gain d (4^i*h)/√(4^i*h) ≤
      4*√d/√h + 200000/√√h := by
  have he (i : ℕ) : (i+1:ℝ)*gain d (4^i*h)/√(4^i*h) ≤
      √d*((i+1:ℝ)/√(4^i*h)) + 10000*((i+1:ℝ)/√√(4^i*h)) := by
    have ht : 0 < 4^i*h := by positivity
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (gain_bound hd hd' ht) (by positivity)) (sqrt_nonneg _)).trans_eq ?_
    field_simp
    ring_nf
    rw [sq_sqrt (sqrt_nonneg _)]
  refine (sum_le_sum fun i _ => he i).trans ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left (indexSeries hh j) (sqrt_nonneg d))
    (mul_le_mul_of_nonneg_left (quarter hh j)
      (by norm_num : (0:ℝ) ≤ 10000))).trans_eq (by ring)

end Crest
end Moat
