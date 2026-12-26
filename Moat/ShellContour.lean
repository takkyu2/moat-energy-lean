module

public import Moat.ShellProfile

/-! # Linear loss on removing the ends of the contour charts
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace LogShell

open MeasureTheory Contour Tube
variable {x y β b M : ℝ}

theorem ends (e : Arc) (hm : ∀ z ∈ Set.Icc (0:ℝ) 1, inverseWeight e z ≤ M)
    (hβ : 0 < β) (hβ' : β ≤ 1/3) :
    (∫ z in Set.Ioo (0:ℝ) 1, integrand e z) ≤
      (∫ z in core β, integrand e z) + 2*β*M := by
  have hi {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
      IntervalIntegrable (inverseWeight e) MeasureTheory.volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab ((continuous_weight e).mono
      (Set.Icc_subset_Icc ha hb))
  have bound {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
      (∫ z in a..b, inverseWeight e z) ≤ (b-a)*M := by
    have hv := intervalIntegral.integral_mono_on hab (hi ha hb hab) intervalIntegrable_const
      (fun z hz => hm z (Set.Icc_subset_Icc ha hb hz))
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using hv
  have h₁ := hi (a:=0) le_rfl (by linarith) hβ.le
  have h₂ := hi (a:=β) (b:=1-β) hβ.le (by linarith) (by linarith)
  have h₃ := hi (a:=1-β) (b:=1) (by linarith) le_rfl (by linarith)
  have he : Set.EqOn (integrand e) (inverseWeight e) (Set.Ioo 0 1) :=
    fun z hz => cancel_axis e (Set.Ioo_subset_Ioc_self hz)
  rw [setIntegral_congr_fun measurableSet_Ioo he,
    setIntegral_congr_fun (show MeasurableSet (core β) from measurableSet_Icc)
      (he.mono (core_sub hβ)),core,integral_Icc_eq_integral_Ioc,←integral_Ioc_eq_integral_Ioo,
    ←intervalIntegral.integral_of_le zero_le_one,
    ←intervalIntegral.integral_of_le (by linarith : β ≤ 1-β)]
  linarith only [intervalIntegral.integral_add_adjacent_intervals h₁ h₂,
    intervalIntegral.integral_add_adjacent_intervals (h₁.trans h₂) h₃,
    bound (a:=0) le_rfl (by linarith) hβ.le,
    bound (a:=1-β) (b:=1) (by linarith) le_rfl (by linarith)]

theorem choose_core :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1/3 ∧ ∀ x : ℝ, 1 ≤ x →
      ratio x * phaseI ≤ π * ∑ e : Arc, ∫ z in core (b/x), integrand e z := by
  have hv (e : Arc) : ∃ M : ℝ, ∀ z ∈ Set.Icc (0:ℝ) 1, inverseWeight e z ≤ M := by
    obtain ⟨M,h⟩ := isCompact_Icc.bddAbove_image (continuous_weight e)
    exact ⟨M,fun z hz => h (Set.mem_image_of_mem _ hz)⟩
  choose M hm using hv
  let C := 1+|∑ e, M e|
  have hc : 0 < C := by unfold C;positivity
  have hp := phaseI_pos
  let b := min (1/3) (phaseI/(4*π*C))
  have hb : 0 < b := by unfold b;positivity
  have hb' : b ≤ 1/3 := min_le_left ..
  have hm' : b*(4*π*C) ≤ phaseI := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨b,hb,hb',fun x hx => ?_⟩
  have hx' := zero_lt_one.trans_le hx
  have hβ : 0 < b/x := by positivity
  have hβ' := (div_le_self hb.le hx).trans hb'
  have ha := sum_le_sum (s := univ) fun e _ => ends e (hm e) hβ hβ'
  rw [sum_add_distrib,←mul_sum] at ha
  have hu : (∑ e, M e) ≤ C := (le_abs_self _).trans (by unfold C;linarith)
  have hw : π * (2*(b/x) * ∑ e, M e) ≤ phaseI/(x+1) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ π * (2*(b/x)*C)*(2*x) := by gcongr; linarith
      _ = b*(4*π*C) := by field_simp;norm_num
      _ ≤ phaseI := hm'
  have hd : ratio x * phaseI = phaseI - phaseI/(x+1) := by
    rw [ratio];field_simp;ring
  rw [hd]
  change π * (∑ e, ∫ z in Set.Ioo (0:ℝ) 1, integrand e z) - phaseI/(x+1) ≤ _
  linarith only [hw,mul_le_mul_of_nonneg_left ha pi_pos.le]

end LogShell
end Moat
