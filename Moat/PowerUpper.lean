module

public import Moat.Kernel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Unconditional n^(5/2) upper bound for both interactions
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace HC
variable {L M K : ℕ} [NeZero L]

theorem tune_width {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/4) :
    ∃ M : ℕ, 0 < M ∧ t*M ≤ 1 ∧ 1/M ≤ 2*t := by
  let M := ⌊1/t⌋₊
  have hp : 1 ≤ 1/t := (one_le_div ht).mpr (by linarith)
  have hm : 1 ≤ M := Nat.le_floor (by simpa using hp)
  have hM : 0 < (M : ℝ) := by exact_mod_cast hm
  have hl : (M : ℝ) ≤ 1/t := Nat.floor_le (by positivity)
  have hh : 1/t < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [div_lt_iff₀ ht] at hh
  exact ⟨M,hm,by rw [mul_comm]; exact (le_div_iff₀ ht).mp hl,
    (div_le_iff₀ hM).mpr (by linarith)⟩

theorem amplitude_small {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/(2^30))
    (h : t*M ≤ 1) :
    amplitude t M ^ 2 ≤ 16384 * t^3 ∧
    (64*M*amplitude t M)^2 ≤ 67108864 * t ∧
    8 * amplitude t M ≤ t ∧ 64*M*amplitude t M ≤ 1/4 := by
  have ha : amplitude t M ^ 2 ≤ 16384 * t^3 := by
    rw [amplitude,mul_pow,sq_sqrt (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ t^3 by positivity)]
  have hs : (64*M*amplitude t M)^2 ≤ 67108864 * t := by
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left ha (sq_nonneg _)).trans ?_
    have h' := pow_le_pow_left₀ (by positivity : 0 ≤ t*M) h 2
    linarith [mul_le_mul_of_nonneg_left h' ht.le]
  refine ⟨ha,hs,le_of_sq_le_sq ?_ ht.le,le_of_sq_le_sq ?_ (by norm_num)⟩
  · rw [mul_pow]
    linarith [mul_le_mul_of_nonneg_left ht' (sq_nonneg t),sq_nonneg t]
  · linarith

theorem power_of_t (u : Repulsion) {n t : ℝ} (hn : 0 < n) (hn' : n < 1)
    (ht : 0 < t) (ht' : t ≤ 1/(2^30)) (hnt : n ≤ (t/2)^2) :
    reduced u n ≤ 10^23 * t^5 := by
  have hu : t ≤ 1/4 := by linarith
  obtain ⟨M,hM,hw,hw'⟩ := tune_width ht hu
  obtain ⟨ha,hs,ha',hs'⟩ := amplitude_small ht ht' hw
  have hp : 0 ≤ amplitude t M := by unfold amplitude; positivity
  refine (dimer_bulk u hn hn' ht.le hu hM hs' ha' hnt).trans ?_
  have hb : 3 * amplitude t M / M ≤ 6 * t * amplitude t M := by
    simp only [div_eq_mul_inv] at hw' ⊢
    linarith [mul_le_mul_of_nonneg_left hw' hp]
  refine le_trans (b := (10^9 * t * amplitude t M)^2)
    (pow_le_pow_left₀ (by positivity) ?_ 2) ?_
  · linarith [mul_le_mul_of_nonneg_right hs hp,mul_le_mul_of_nonneg_right ha' hp,
      mul_nonneg ht.le hp]
  · rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left ha (sq_nonneg _)).trans ?_
    linarith [show 0 ≤ t^5 by positivity]

theorem five_halves {n : ℝ} (hn : 0 < n) : n ^ (5/2 : ℝ) = n^2 * √n := by
  rw [show (5/2 : ℝ) = (↑(2:ℕ) : ℝ) + 1/2 by norm_num,rpow_add hn,←sqrt_eq_rpow,
    rpow_natCast]

theorem power_upper (u : Repulsion) {n : ℝ} (hn : 0 < n) (hn' : n < 1) :
    reduced u n ≤ 10^29 * n ^ (5/2 : ℝ) := by
  rw [five_halves hn]
  have hs : 0 < √n := sqrt_pos.mpr hn
  have he : n = (√n)^2 := (sq_sqrt hn.le).symm
  by_cases hh : 2 * √n ≤ 1/(2^30)
  · refine (power_of_t u hn hn' (by positivity) hh
      (by rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),sq_sqrt hn.le])).trans ?_
    conv => rhs; arg 2; arg 1; rw [he]
    linarith [show 0 ≤ (√n)^5 by positivity]
  · refine (reduced_le_nine u hn hn').trans ?_
    have hh' : 1/(2^31) ≤ √n := by linarith
    have h3 := pow_le_pow_left₀ (by positivity) hh' 3
    have hc : 9 ≤ 10^29 * (√n)^3 := by linarith
    refine (mul_le_mul_of_nonneg_right hc hn.le).trans_eq ?_
    calc
      _ = 10^29 * (n^2 * √n) := by
        rw [show (√n)^3 = n * √n by rw [pow_succ,sq_sqrt hn.le]]
        ring

end HC
end Moat
