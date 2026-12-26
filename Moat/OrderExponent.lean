module

public import Moat.OrderExponentSpec
public import Moat.SpiralOrder
public import Moat.Asymptotic

/-! # The logarithmic exponent of the canonical energy
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace


theorem log_ratio_limit {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    Tendsto (fun n => log ((c*γ*diluteScale n) / (γ*n^(5/2:ℝ))) / log (ell n))
      (𝓝[>] 0) (𝓝 (-(1/2))) := by
  have hl : Tendsto (fun n => log (ell n)) (𝓝[>] (0:ℝ)) atTop :=
    tendsto_log_atTop.comp tendsto_ell
  have h₁ : Tendsto (fun n => log c / log (ell n)) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  have h₂ := h₁.sub_const (1/2)
  rw [zero_sub] at h₂
  refine h₂.congr' ?_
  filter_upwards [Dilute.small] with n hn
  have hn' := hn.1
  have hp : 0 < ell n := zero_lt_one.trans hn.2.2
  have he := log_pos hn.2.2
  rw [show c*γ*diluteScale n / (γ*n^(5/2:ℝ)) = c/√(ell n) by
    unfold diluteScale;field_simp,log_div hc.ne' (by positivity),log_sqrt hp.le]
  field_simp

theorem log_exponent : Spec.LogExponent := by
  intro γ hγ u
  obtain ⟨c,hc,hl⟩ := lower_order u
  obtain ⟨C,hC,hu⟩ := upper_order
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (log_ratio_limit hc hγ) (log_ratio_limit hC hγ) ?_ ?_
  · filter_upwards [Dilute.small,hl] with n hn hb
    have hn' := hn.1
    have hp : 0 < ell n := zero_lt_one.trans hn.2.2
    exact div_le_div_of_nonneg_right (log_le_log
      (by unfold diluteScale;positivity) (div_le_div_of_nonneg_right (hb γ hγ)
        (by positivity))) (log_pos hn.2.2).le
  filter_upwards [Dilute.small,hu] with n hn hb
  have hn' := hn.1
  have hE := energy_pos hγ u hn' hn.2.1
  exact div_le_div_of_nonneg_right (log_le_log
    (by positivity) (div_le_div_of_nonneg_right (hb γ hγ u) (by positivity))) (log_pos hn.2.2).le

end Moat
