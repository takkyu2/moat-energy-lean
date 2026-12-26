module

public import Moat.SideShift

/-! # Geometric sums of the clipped errors over the annuli
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Side
open Moat.Chords Moat.Window
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {t σ d u v : ℝ}


open Moat.Spectral Moat.Localized Moat.Dual
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R : Finset (Site L)}
    {a b c e r h : ℝ}


def prog (d t : ℝ) := 6/d * (√t/(d+√t))

theorem sqrt_next (_ht : 0 < t) : √(4*t) = 2*√t := by
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
  rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num)]

theorem progress_cap (hd : 0 < d) (ht : 0 < t) :
    cap d t / √t ≤ prog d (4*t) - prog d t := by
  have hx := sqrt_pos.mpr ht
  have hs : cap d t * ((d+√t)*(d+2*√t)) ≤ 6*(√t)^2 := by
    rcases le_total (√t) d with he|he
    · refine (mul_le_mul (min_le_right 1 (t/d^2))
        (show (d+√t)*(d+2*√t) ≤ 6*d^2 from
          (mul_le_mul (by linarith : d+√t ≤ 2*d) (by linarith : d+2*√t ≤ 3*d)
            (by positivity) (by positivity)).trans_eq (by ring))
        (by positivity) (by positivity)).trans_eq ?_
      rw [sq_sqrt ht.le]
      field_simp
    refine (mul_le_mul_of_nonneg_right (min_le_left 1 (t/d^2)) (by positivity)).trans ?_
    rw [one_mul]
    exact (mul_le_mul (by linarith : d+√t ≤ 2*√t) (by linarith : d+2*√t ≤ 3*√t)
      (by positivity) (by positivity)).trans_eq (by ring)
  unfold prog
  rw [sqrt_next ht]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hs hd.le]

theorem capSeries (hd : 0 < d) (hh : 0 < h) (j : ℕ) :
    ∑ i ∈ range (j+1), cap d (4^i*h)/√(4^i*h) ≤ 6/d := by
  have he : ∀ i : ℕ, cap d (4^i*h)/√(4^i*h) ≤
      prog d (4^(i+1)*h) - prog d (4^i*h) := by
    intro i
    rw [pow_succ',mul_assoc]
    exact progress_cap hd (by positivity)
  refine (sum_le_sum fun i _ => he i).trans ?_
  rw [sum_range_sub (fun i => prog d (4^i*h))]
  rw [sub_le_iff_le_add]
  refine le_add_of_le_of_nonneg ?_ (by unfold prog;positivity)
  unfold prog
  exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀
    (le_add_of_nonneg_left hd.le) (by positivity))

theorem partialSeries (hd : 0 < d) (hh : 0 < h) (j : ℕ) :
    ∑ i ∈ range (j+1), partialCap d h i / √(4^i*h) ≤ 12/d := by
  have hi : (∑ i ∈ range (j+1), partialCap d h i / √(4^i*h)) +
      partialCap d h j / √(4^j*h) =
      2*∑ i ∈ range (j+1), cap d (4^i*h)/√(4^i*h) := by
    induction j with
    | zero =>
      simp [partialCap,two_mul]
    | succ j ih =>
      rw [sum_range_succ _ (j+1),sum_range_succ _ (j+1),partialCap_succ,pow_succ',mul_assoc,
        sqrt_next (by positivity : 0 < 4^j*h)]
      linear_combination ih
  have he := (cap_nonneg d (by positivity : 0 ≤ 4^j*h)).trans (partialCap_last d hh j)
  refine (le_add_of_nonneg_right (div_nonneg he (sqrt_nonneg (4^j*h)))).trans (hi.trans_le ?_)
  exact (mul_le_mul_of_nonneg_left (capSeries hd hh j) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem indexSeries (hh : 0 < h) (j : ℕ) :
    ∑ i ∈ range (j+1), (i+1:ℝ) / √(4^i*h) ≤ 4/√h := by
  have hi : (∑ i ∈ range (j+1), (i+1:ℝ) / √(4^i*h)) +
      (j+3:ℝ) / √(4^j*h) = 4/√h := by
    induction j with
    | zero =>
      simp
      ring
    | succ j ih =>
      rw [sum_range_succ _ (j+1),pow_succ',mul_assoc,
        sqrt_next (by positivity : 0 < 4^j*h)]
      push_cast
      linear_combination ih
  exact (le_add_of_nonneg_right (by positivity)).trans_eq hi

theorem factor_large (hd : 0 < d) (ht : 0 < t) :
    factor d t ≤ √d + 100000000 * cap d t := by
  unfold factor
  split
  · exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (cap_nonneg d ht.le))
  rename_i he
  apply le_add_of_nonneg_of_le (sqrt_nonneg _)
  rw [cap,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 100000000),le_min_iff,
    ←mul_div_assoc,le_div_iff₀ (by positivity)]
  constructor <;> linarith

theorem factorSeries (hd : 0 < d) (hh : 0 < h) (j : ℕ) :
    ∑ i ∈ range (j+1), (i+1:ℝ)*factor d (4^i*h)/√(4^i*h) ≤
      4*√d/√h + 600000000*(j+1:ℝ)/d := by
  have he (i : ℕ) (hi : i ∈ range (j+1)) :
      (i+1:ℝ)*factor d (4^i*h)/√(4^i*h) ≤
        √d*((i+1:ℝ)/√(4^i*h)) + 100000000*(j+1:ℝ)*(cap d (4^i*h)/√(4^i*h)) := by
    have hx := Nat.le_of_lt_succ (mem_range.mp hi)
    have ht : 0 < 4^i*h := by positivity
    have hb := cap_nonneg d ht.le
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (factor_large hd ht) (by positivity)) (sqrt_nonneg _)).trans ?_
    rw [mul_add,add_div]
    refine add_le_add (le_of_eq (by ring)) ?_
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show (i+1:ℝ) ≤ j+1 by exact_mod_cast Nat.succ_le_succ hx)
      (by positivity)) (sqrt_nonneg _)).trans_eq (by ring)
  refine (sum_le_sum he).trans ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left (indexSeries hh j) (sqrt_nonneg d))
    (mul_le_mul_of_nonneg_left (capSeries hd hh j) (by positivity))).trans_eq (by ring)

end Side
end Moat
