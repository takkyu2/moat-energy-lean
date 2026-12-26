module

public import Moat.Counting

/-! # A uniform telescoping estimate for the local two-annihilation test
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


variable {L : ℕ} [NeZero L] {u : Repulsion} {N : ℕ}
  {ψ : Wave (Site L)} {χ : Site L → Wave (Site L)}

def signal (ψ : Wave (Site L)) (χ : Site L → Wave (Site L)) (s : Finset (Site L)) :=
  ∑ x, (⟪χ x,band s x (band s x ψ)⟫_ℂ).re

def transfer (ψ : Wave (Site L)) (χ : Site L → Wave (Site L))
    (t d : Finset (Site L)) :=
  ∑ x, (⟪raise (kernel t x) (χ x),band d x ψ⟫_ℂ).re

theorem signal_step (ψ : Wave (Site L)) (χ : Site L → Wave (Site L))
    {s t : Finset (Site L)} (h : s ⊆ t) :
    signal ψ χ t - signal ψ χ s = transfer ψ χ t (t \ s) + transfer ψ χ s (t \ s) := by
  unfold signal transfer
  rw [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [raise_adj, raise_adj, band_sub h]
  change _ = (⟪χ x,band t x (band t x ψ - band s x ψ)⟫_ℂ).re +
    (⟪χ x,band s x (band t x ψ - band s x ψ)⟫_ℂ).re
  rw [map_sub, map_sub, band_comm t s]
  simp only [inner_sub_right,Complex.sub_re]
  ring

def Test (ψ : Wave (Site L)) (χ : Site L → Wave (Site L)) : Prop :=
  (∀ x, ‖χ x‖ ≤ 1) ∧
    ∀ (s : Finset (Site L)) (x : Site L),
      ‖raise (kernel s x) (χ x)‖ ≤ ‖band s x ψ‖ + 2 * √(s.card / volume L)

theorem find_test (h : State u N ψ) (s : Finset (Site L)) :
    ∃ χ, Test ψ χ ∧
      (∑ x, ‖band s x ψ‖ ^ 2) - (s.card : ℝ) ≤ signal ψ χ s := by
  choose χ h₁ h₂ h₃ using fun x => pair_test h.fixed (kernel s x)
  refine ⟨χ,⟨fun x => (h₁ x).trans_eq h.unit,fun t x => ?_⟩,?_⟩
  · simpa only [h.unit, kernel_weight, mul_one,band] using h₃ x (kernel t x)
  · have he : (∑ _ : Site L, (s.card : ℝ) / volume L) = s.card := by
      rw [sum_const,card_univ,card_site,nsmul_eq_mul,Nat.cast_pow]
      exact mul_div_cancel₀ _ (volume_pos L).ne'
    have hsum := sum_le_sum (s := univ) (fun x _ => h₂ x)
    simpa only [kernel_weight, h.unit, one_pow, mul_one, sum_sub_distrib, he, signal, band]
      using hsum

theorem Test.at_total (hc : Test ψ χ) :
    signal ψ χ univ ≤ √(volume L * pairs ψ) := by
  have h (x : Site L) :
      (⟪χ x, ann x (ann x ψ)⟫_ℂ).re ≤ 1 * ‖ann x (ann x ψ)‖ :=
    (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hc.1 x) (norm_nonneg _)))
  unfold signal
  simp_rw [band_total]
  refine (sum_le_sum (s := univ) (fun x _ => h x)).trans ?_
  have he := Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : Site L => (1 : ℝ))
    (fun x => ‖ann x (ann x ψ)‖)
  rw [Real.sqrt_mul (volume_pos L).le]
  simpa only [one_pow,sum_const, card_univ, card_site, nsmul_eq_mul, mul_one,
    Nat.cast_pow, volume, pairs] using he

theorem Test.creation (hc : Test ψ χ) (h : State u N ψ) (t : Finset (Site L)) :
    ∑ x, ‖raise (kernel t x) (χ x)‖ ^ 2 ≤ 2 * (N : ℝ) + 8 * t.card := by
  calc
    _ ≤ ∑ x, (2 * ‖band t x ψ‖ ^ 2 + 8 * ((t.card : ℝ) / volume L)) := by
      refine sum_le_sum fun x _ =>
        (pow_le_pow_left₀ (norm_nonneg _) (hc.2 t x) 2).trans ?_
      have hp := volume_pos L
      have he : 0 ≤ (t.card : ℝ) / volume L := by positivity
      linarith only [Real.sq_sqrt he, sq_nonneg (‖band t x ψ‖ - 2 * √(t.card / volume L))]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const,card_univ,card_site,
        nsmul_eq_mul,Nat.cast_pow]
      have he : (L : ℝ)^2 * (t.card / volume L) = t.card := mul_div_cancel₀ _ (volume_pos L).ne'
      rw [he]
      linarith [band_mass_le h t]

theorem Test.transfer_le (hc : Test ψ χ) (h : State u N ψ)
    {s : ℝ} (hs : 0 < s) (hn : (N : ℝ) ≤ 32 * s * volume L)
    (t d : Finset (Site L)) (ht : (t.card : ℝ) ≤ 32 * s * volume L)
    (hd : ∀ k ∈ d, k ∉ shell L s) :
    |transfer ψ χ t d| ≤ 20 * √(volume L * kinetic ψ / s) := by
  unfold transfer
  refine (abs_sum_le_sum_abs ..).trans <| le_trans ?_ <|
    (sum_le_sum (s := univ) (fun x _ =>
      norm_inner_le_norm (𝕜 := ℂ) (raise (kernel t x) (χ x)) (band d x ψ))).trans ?_
  · exact sum_le_sum fun _ _ => Complex.abs_re_le_norm _
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  let A := ∑ x, ‖raise (kernel t x) (χ x)‖ ^ 2
  let B := ∑ x, ‖band d x ψ‖ ^ 2
  have hA : A ≤ 400 * s * volume L := by
    have hp := mul_pos hs (volume_pos L)
    unfold A
    linarith only [hc.creation h t, hn, ht,hp]
  have ha : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
  have ht' : s^2 * B ≤ kinetic ψ := shell_tail hs hd ψ
  have hp := volume_pos L
  have hT := kinetic_nonneg ψ
  refine le_of_sq_le_sq ?_ (by positivity)
  change (√A * √B)^2 ≤ _
  rw [mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt (by positivity)]
  rw [← mul_div_assoc, le_div_iff₀ hs]
  linarith only [mul_le_mul_of_nonneg_right hA (mul_nonneg hb hs.le),
    mul_le_mul_of_nonneg_left ht' hp.le]

theorem Test.step (hc : Test ψ χ) (h : State u N ψ)
    {s : ℝ} (hs : 0 < s) (hL : 1 ≤ s * L) (hn : (N : ℝ) ≤ 32 * s * volume L) :
    signal ψ χ (shell L s) ≤ signal ψ χ (shell L (4*s)) +
      40 * √(volume L * kinetic ψ / s) := by
  have he := signal_step ψ χ (shell_mono L (by linarith : s ≤ 4*s))
  have hh : 1 ≤ 4*s*L := by linarith
  have ha := hc.transfer_le h hs hn (shell L s) (shell L (4*s) \ shell L s)
    (by linarith [shell_card hs.le hL,mul_pos hs (volume_pos L)])
    (fun _ hk => (mem_sdiff.mp hk).2)
  have hb := hc.transfer_le h hs hn (shell L (4*s)) (shell L (4*s) \ shell L s)
    (by linarith [shell_card (by positivity : 0 ≤ 4*s) hh])
    (fun _ hk => (mem_sdiff.mp hk).2)
  linarith only [he,(abs_le.mp ha).1,(abs_le.mp hb).1]

theorem Test.telescope (hc : Test ψ χ) (h : State u N ψ)
    (j : ℕ) {s : ℝ} (hs : 0 < s) (hL : 1 ≤ s * L)
    (hn : (N : ℝ) ≤ 32 * s * volume L) (hj : 3 ≤ 4^j * s) :
    signal ψ χ (shell L s) ≤ signal ψ χ univ +
      80 * √(volume L * kinetic ψ / s) := by
  induction j generalizing s with
  | zero =>
    rw [pow_zero, one_mul] at hj
    rw [shell_full L hj]
    exact le_add_of_nonneg_right (by positivity)
  | succ j ih =>
    rw [pow_succ,mul_assoc] at hj
    have ht := ih (by positivity : 0 < 4*s) (by linarith)
      (by linarith [mul_pos hs (volume_pos L)]) hj
    have he : √(volume L * kinetic ψ / (4*s)) = √(volume L * kinetic ψ / s) / 2 := by
      rw [show volume L * kinetic ψ / (4*s) = (volume L * kinetic ψ / s) / 2^2 by ring,
        Real.sqrt_div' _ (by norm_num), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [he] at ht
    linarith only [hc.step h hs hL hn,ht]

theorem shell_loss (h : State u N ψ) {s : ℝ} (hs : 0 < s) :
    (N : ℝ) ≤ (∑ x, ‖band (shell L s) x ψ‖^2) + kinetic ψ / s^2 := by
  let t := univ \ shell L s
  have he := shell_tail hs (t := t) (fun _ hk => (mem_sdiff.mp hk).2) ψ
  have ht : (∑ x, ‖band t x ψ‖^2) ≤ kinetic ψ / s^2 :=
    (le_div_iff₀' (by positivity : 0 < s^2)).mpr he
  rw [band_mass] at ht
  rw [band_mass, ← mode_mass h, ← sum_sdiff (subset_univ (shell L s)), add_comm]
  exact add_le_add le_rfl ht

/-- Uniform local-mode bound in total-number normalization, before optimizing
the tube width or passing to either limit. -/
theorem tube_estimate (h : State u N ψ) {s : ℝ} (hs : 0 < s) (hL : 1 ≤ s * L)
    (hn : (N : ℝ) ≤ 32 * s * volume L) :
    (N : ℝ) ≤ 8 * s * volume L + kinetic ψ / s^2 +
      √(volume L * pairs ψ) + 80 * √(volume L * kinetic ψ / s) := by
  obtain ⟨χ,hc,ht⟩ := find_test h (shell L s)
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (3/s) (by norm_num : (1:ℝ) < 4)
  have hs' := hc.telescope h j hs hL hn ((div_lt_iff₀ hs).mp hj).le
  linarith only [hs',hc.at_total,ht,shell_loss h hs,shell_card hs.le hL]

end Moat
