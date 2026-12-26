module

public import Moat.PatchCombine

/-! # Radial scales with controlled counts for the two telescopes
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Patchwork
open Moat.Chords Moat.Shear Moat.Fringe
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
open Moat.Ascent
variable {x z a b ε β δ : ℝ} {m n j : ℕ}

theorem log_four : 1 ≤ log 4 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
  rw [one_div,log_inv] at h
  rw [show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat]
  linarith

theorem power (h : log t ≤ z) : t ≤ 4^⌈z⌉₊ := by
  by_cases ht : 0 < t
  · rw [←log_le_log_iff ht (by positivity),log_pow]
    exact (h.trans (Nat.le_ceil _)).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) log_four)
  exact (le_of_not_gt ht).trans (by positivity)

theorem reach (s : Zone x z) : 1 ≤ 4^⌈z^4⌉₊*x^4 := by
  have hx := s.pos
  apply (div_le_iff₀ (by positivity : 0 < x^4)).mp
  exact power (le_of_eq s.value.symm)

theorem count (hz : 1 ≤ z) : √(⌈z^2⌉₊:ℝ) ≤ 2*z := by
  apply sqrt_le_iff.mpr
  have ht := Nat.ceil_lt_add_one (sq_nonneg z)
  exact ⟨by positivity,by linarith only [ht,one_le_pow₀ (n:=2) hz]⟩

theorem length (hz : 1 ≤ z) : √(⌈z^4⌉₊:ℝ) ≤ 2*z^2 := by
  rw [show z^4 = (z^2)^2 by ring]
  exact count (one_le_pow₀ hz)

theorem index (ht : 0 < t) (hd : t ≤ d) (hm : d ≤ 4^m*t) :
    ∃ j : ℕ, j ≤ m ∧ ∃ h : ℝ, t ≤ h ∧ h ≤ 4*t ∧ 4^j*h = d := by
  induction m with
  | zero =>
    simp only [pow_zero,one_mul] at hm
    exact ⟨0,le_rfl,d,hd,by linarith,by simp⟩
  | succ m ih =>
    by_cases he : d ≤ 4^m*t
    · obtain ⟨j,hj,hh⟩ := ih he
      exact ⟨j,Nat.le_succ_of_le hj,hh⟩
    rw [pow_succ,mul_assoc] at hm
    exact ⟨m,Nat.le_succ _,d/4^m,(le_div_iff₀' (by positivity)).mpr (le_of_not_ge he),
      (div_le_iff₀' (by positivity)).mpr hm,mul_div_cancel₀ _ (by positivity)⟩

theorem width_choice (s : Zone x z) (ha : 0 < a) (hab : a ≤ b)
    (ha' : 4 ≤ a*z) (hb : b*x^2*z^2 ≤ 1/100) :
    ∃ j : ℕ, √j ≤ 2*z^2 ∧ ∃ h : ℝ,
      x^3/z ≤ h ∧ h ≤ 4*(x^3/z) ∧ h ≤ a*x^2*z^2 ∧ 4^j*h = b*x^2*z^2 := by
  have hx := s.pos
  have hz := s.zpos
  have ht : 4*(x^3/z) ≤ a*x^2*z^2 := by
    rw [←mul_div_assoc,div_le_iff₀ hz]
    have hi := mul_le_mul_of_nonneg_right ha' (sq_nonneg x)
    have hp := mul_le_mul_of_nonneg_right s.tiny (sq_nonneg x)
    have hi' := le_mul_of_one_le_right (by positivity : 0 ≤ a*z*x^2) (one_le_pow₀ (n:=2) s.one)
    linarith only [hi,hp,hi']
  have hl : x^4 ≤ x^3/z := by
    rw [le_div_iff₀ hz]
    have h := s.use (by decide : 1 ≤ 100)
    rw [pow_one] at h
    linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ x^3)]
  obtain ⟨j,hj,h,hh,hh',he⟩ := index (by positivity : 0 < x^3/z)
    (show x^3/z ≤ b*x^2*z^2 from le_trans
      (by linarith [show 0 < x^3/z by positivity] : x^3/z ≤ a*x^2*z^2) (by gcongr))
    ((hb.trans (by norm_num : (1:ℝ)/100 ≤ 1)).trans
      ((reach s).trans (mul_le_mul_of_nonneg_left hl (by positivity))))
  exact ⟨j,(sqrt_le_sqrt (Nat.cast_le.mpr hj)).trans (length s.one),h,hh,hh',hh'.trans ht,he⟩

end Patchwork
end Moat
