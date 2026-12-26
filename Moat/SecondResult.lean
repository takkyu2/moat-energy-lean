module

public import Moat.SecondBounds

/-! # The second logarithm including a bounded residual
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour
/-- Equation (LT1), with a common threshold for all positive overall energy scales. -/
theorem LT1 (u : Repulsion) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in 𝓝[>] (0:ℝ), ∀ γ : ℝ, 0 < γ →
      |energy γ u n/(γ*diluteScale n) - 1/phaseI*(1-log (ell n)/(2*ell n))| ≤ C/ell n := by
  obtain ⟨A,hA,ha⟩ := loglog_upper
  obtain ⟨B,hB,hb⟩ := loglog_lower u
  have hi := phaseI_pos
  refine ⟨(A+B)/phaseI,by positivity,?_⟩
  filter_upwards [ha,hb,Dilute.small] with n hu hd hn
  intro γ hγ
  have he := zero_lt_one.trans hn.2.2
  have hv := show 0 < γ*diluteScale n from mul_pos hγ (Dilute.scale_pos hn.1 hn.2.2)
  rw [←mul_le_mul_iff_right₀ hi,← abs_of_pos hi,← abs_mul,abs_of_pos hi,
    mul_sub,←mul_div_assoc,←mul_assoc,mul_one_div_cancel hi.ne',one_mul,
    ←mul_div_assoc,mul_div_cancel₀ _ hi.ne',add_div]
  exact abs_le.mpr ⟨by linarith only [hd γ hγ,div_pos hA he],
    by linarith only [hu γ hγ u,div_pos hB he]⟩

/-- Equation (LT2). This does not identify the limit of the residual. -/
theorem LT2 (u : Repulsion) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in 𝓝[>] (0:ℝ), ∀ γ : ℝ, 0 < γ →
      |residual γ u n| ≤ C := by
  obtain ⟨A,hA,ha⟩ := residual_floor
  obtain ⟨B,hB,hb⟩ := residual_ceiling u
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [ha,hb] with n hl hu
  intro γ hγ
  exact abs_le.mpr ⟨by linarith only [hl γ hγ u,hB],by linarith only [hu γ hγ,hA]⟩

theorem sublog_residual {γ : ℝ} (hγ : 0 < γ) (u : Repulsion) :
    Tendsto (fun n => residual γ u n / log (ell n)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,_,h⟩ := LT2 u
  have h₁ : Tendsto (fun n => -C/log (ell n)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop Dilute.log_ell_top
  have h₂ : Tendsto (fun n => C/log (ell n)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop Dilute.log_ell_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
  · filter_upwards [h,Dilute.small] with n h' hn
    exact div_le_div_of_nonneg_right (abs_le.mp (h' γ hγ)).1 (log_pos hn.2.2).le
  filter_upwards [h,Dilute.small] with n h' hn
  exact div_le_div_of_nonneg_right (abs_le.mp (h' γ hγ)).2 (log_pos hn.2.2).le

theorem loglog_iff_residual {γ : ℝ} (hγ : 0 < γ) (u : Repulsion) :
    Spec.LogLog γ u ↔ Tendsto (fun n => residual γ u n / Real.log (ell n)) (𝓝[>] 0) (𝓝 0) :=
  Dilute.loglog_iff hγ u

theorem loglog {γ : ℝ} (hγ : 0 < γ) (u : Repulsion) : Spec.LogLog γ u :=
  (loglog_iff_residual hγ u).mpr (sublog_residual hγ u)

end Moat
