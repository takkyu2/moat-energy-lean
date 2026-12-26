module

public import Moat.LogTrialRoot

/-! # Uniform second-logarithm bound, additive upper error and residual floor
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace LogTrial

open Moat.Duet Moat.Contour
variable {B R N : ℕ} [NeZero B] {Q : Site B} {f : Site B → ℝ} {T : Kernel B}
    {Z C P L t w n a b d g y x v : ℝ}

open Dilute

theorem ratio_upper (u : Repulsion) {γ : ℝ} (hγ : 0 < γ) (hn : 0 < n)
    (hl : 1 < ell n) (h : reduced u n ≤ E₀ n*(1/phaseI+C/twiceLog n)) :
    ratio γ u n ≤ 1 + phaseI*C/twiceLog n := by
  have hi := phaseI_pos
  have he := base_pos hn hl
  have hd := twice_pos hl
  rw [ratio,energy,div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hγ.le) hi.le).trans_eq ?_
  field_simp

theorem normal_upper (hC : 0 < C) (u : Repulsion) {γ : ℝ} (hγ : 0 < γ) (hn : 0 < n)
    (hl : 1 < ell n) (h : reduced u n ≤ E₀ n*(1/phaseI+C/twiceLog n)) :
    normalized γ u n ≤ 1-log (ell n)/(2*ell n)+(4+phaseI*C)/ell n := by
  have hp := zero_lt_one.trans hl
  have hd := twice_pos hl
  have he := base_pos hn hl
  have hs := scale_pos hn hl
  have hi := phaseI_pos
  have h₀ : ell n ≤ twiceLog n := le_add_of_nonneg_right (Real.log_pos hl).le
  have h₁ : E₀ n/diluteScale n ≤ 1 := by
    rw [relative_root hn hl,div_le_one (by positivity)]
    exact sqrt_le_sqrt h₀
  have h₂ : E₀ n/diluteScale n ≤ 1-log (ell n)/(2*ell n)+4/ell n := by
    rw [relative_root hn hl]; exact root_cost hl
  have h₃ := div_le_div_of_nonneg_left (mul_pos hi hC).le hp h₀
  have h₄ := mul_le_of_le_one_right (by positivity : 0 ≤ phaseI*C/twiceLog n) h₁
  rw [show normalized γ u n = ratio γ u n * (E₀ n/diluteScale n) by
    rw [normalized,ratio];field_simp]
  refine (mul_le_mul_of_nonneg_right (ratio_upper u hγ hn hl h)
    (div_nonneg he.le hs.le)).trans ?_
  rw [add_div]
  linarith only [h₂,h₃,h₄]

theorem floor (u : Repulsion) {γ : ℝ} (hγ : 0 < γ) (hn : 0 < n) (hn' : n < 1)
    (hl : 1 < ell n) (h : ratio γ u n ≤ 1 + C/twiceLog n) :
    -(2*C) ≤ residual γ u n := by
  let r := ratio γ u n
  have hr : 0 < r := ratio_pos hγ u hn hn' hl
  have hd := twice_pos hl
  have h₀ : 3-2*r ≤ 1+residual γ u n/twiceLog n := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
    rw [show (1+residual γ u n/twiceLog n)*r^2 = 1 from scaled_residual hγ u hn hn' hl]
    linarith only [mul_nonneg (sq_nonneg (r-1)) (by positivity : 0 ≤ 2*r+1)]
  change r ≤ _ at h
  apply (div_le_div_iff_of_pos_right hd).mp
  rw [neg_div,mul_div_assoc]
  linarith only [h,h₀]

end LogTrial

open Contour

theorem additive_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in 𝓝[>] (0:ℝ), ∀ γ : ℝ, 0 < γ → ∀ u : Repulsion,
      energy γ u n ≤ γ*(E₀ n/phaseI+C*E₁ n) := by
  obtain ⟨C,hC,h⟩ := LogTrial.upper
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n hn
  intro γ hγ u
  exact mul_le_mul_of_nonneg_left ((hn u).trans_eq (by rw [E₁];ring)) hγ.le

theorem loglog_upper : Spec.LogLogUpper := by
  obtain ⟨C,hC,h⟩ := LogTrial.upper
  have hi := phaseI_pos
  refine ⟨4+phaseI*C,by positivity,?_⟩
  filter_upwards [h,Dilute.small] with n he hn
  intro γ hγ u
  exact LogTrial.normal_upper hC u hγ hn.1 hn.2.2 (he u)

theorem residual_floor :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in 𝓝[>] (0:ℝ), ∀ γ : ℝ, 0 < γ → ∀ u : Repulsion,
      -C ≤ residual γ u n := by
  obtain ⟨C,hC,h⟩ := LogTrial.upper
  have hi := phaseI_pos
  refine ⟨2*(phaseI*C),by positivity,?_⟩
  filter_upwards [h,Dilute.small] with n he hn
  intro γ hγ u
  exact LogTrial.floor u hγ hn.1 hn.2.1 hn.2.2
    (LogTrial.ratio_upper u hγ hn.1 hn.2.2 (he u))
end Moat
