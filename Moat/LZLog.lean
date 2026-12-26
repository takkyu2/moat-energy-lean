module

public import Moat.LZZero
public import Moat.Tilt

/-! # The normal logarithmic moment in the first LZ3 integral
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour MeasureTheory

namespace LZ


def logProfile (t : ℝ) := (lorentz t)^2 * |log t|

theorem logProfile_nonneg (t : ℝ) : 0 ≤ logProfile t := by unfold logProfile; positivity

theorem logProfile_integrable : Integrable logProfile := by
  have hm : Measurable logProfile := by unfold logProfile lorentz; fun_prop
  have h₁ : IntegrableOn logProfile (Set.Ioc (-1) 1) := by
    apply (intervalIntegral.intervalIntegrable_log'.1.abs).mono' hm.aestronglyMeasurable
    filter_upwards with t
    rw [Real.norm_of_nonneg (logProfile_nonneg t),logProfile]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (lorentz_pos _).le (lorentz_le _))
  have h₂ : IntegrableOn logProfile (Set.Ioc (-1) 1)ᶜ := by
    apply integrable_inv_one_add_sq.restrict.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc.compl] with t ht
    have ht' : 1 ≤ |t| := by
      by_contra! hn
      exact ht ⟨(abs_lt.mp hn).1,(abs_lt.mp hn).2.le⟩
    have hb : 0 ≤ log t := (log_abs t) ▸ log_nonneg ht'
    have hj : log t ≤ 1+t^2 := by
      rw [←log_abs]
      exact (log_le_self (abs_nonneg _)).trans (by nlinarith [sq_abs t])
    rw [Real.norm_of_nonneg (logProfile_nonneg t),logProfile,abs_of_nonneg hb,lorentz]
    calc
      _ ≤ (1+t^2)⁻¹^2 * (1+t^2) := mul_le_mul_of_nonneg_left hj (sq_nonneg _)
      _ = _ := by field_simp
  have h := h₁.union h₂
  rwa [Set.union_compl_self,integrableOn_univ] at h

def logMoment := ∫ t, logProfile t

theorem logMoment_nonneg : 0 ≤ logMoment := integral_nonneg logProfile_nonneg

def majorLog (q : Momentum) (t : ℝ) :=
  (Z q t)^2 * |log √(cost q)| + logProfile (t / √(cost q))

variable {q : Momentum}

theorem majorLog_bound (h : 0 < cost q) (t : ℝ) : (Z q t)^2 * |log (|t|)| ≤ majorLog q t := by
  unfold majorLog logProfile
  rw [normalized_Z h,log_abs]
  by_cases ht : t = 0
  · simp only [ht,log_zero,abs_zero,mul_zero]
    positivity
  rw [log_div ht (sqrt_pos.mpr h).ne',←mul_add]
  exact mul_le_mul_of_nonneg_left (by
    have := abs_add_le (log √(cost q)) (log t - log √(cost q))
    rwa [add_sub_cancel] at this) (sq_nonneg _)

theorem majorLog_finite (h : 0 < cost q) : Integrable (majorLog q) ∧
    (∫ t, majorLog q t) = π/2 * √(cost q) * |log √(cost q)| + √(cost q) * logMoment := by
  have hp := sqrt_pos.mpr h
  have h₁ := (radial_sq_integrable h).mul_const |log √(cost q)|
  have h₂ := scales_integral hp.le (scales_div hp) logProfile_integrable
  refine ⟨h₁.add h₂.1,?_⟩
  unfold majorLog Z
  rw [integral_add h₁ h₂.1,integral_mul_const,radial_sq_integral h,h₂.2,logMoment]

theorem logroot_bound (h : 0 < J q) :
    |log √(cost q)| * √(√(J q)) ≤ 6 := by
  have hh := sqrt_le_one.mpr (sqrt_le_one.mpr (J_le q))
  have hc := h.trans_le (J_le_cost q)
  have hπ := cost_le q
  have hl : |log √(cost q)| ≤ 4 + 2 / √(√(J q)) := by
    rw [abs_le]
    constructor
    · have hp := sqrt_pos.mpr (sqrt_pos.mpr h)
      have he := log_le_self (inv_nonneg.mpr hp.le)
      rw [log_inv,log_sqrt (sqrt_nonneg _),log_sqrt h.le] at he
      rw [log_sqrt hc.le,div_eq_mul_inv]
      linarith [log_le_log h (J_le_cost q)]
    · apply (log_le_self (sqrt_nonneg _)).trans
      exact le_add_of_le_of_nonneg ((sqrt_le_left (by norm_num : (0:ℝ) ≤ 4)).mpr
        (by linarith)) (by positivity)
  apply (mul_le_mul_of_nonneg_right hl (sqrt_nonneg _)).trans
  rw [add_mul,div_mul_cancel₀ _ (by positivity)]
  linarith

end LZ
end Moat
