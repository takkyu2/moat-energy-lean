module

public import Moat.LZSecond

/-! # Compact changes of the normal profile and integrability on all charts
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace LZ

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume

def offAxes := {D : Momentum | D.1 ≠ 0 ∧ D.2 ≠ 0}

theorem offAxes_open : IsOpen offAxes :=
  (isOpen_ne_fun continuous_fst continuous_const).inter
    (isOpen_ne_fun continuous_snd continuous_const)

theorem avoid (x : ℝ) : ∀ᵐ t : ℝ, t ≠ x := by
  simp [ae_iff]

theorem offAxes_ae : ∀ᵐ D : Momentum, D ∈ offAxes := by
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae offAxes_open.measurableSet).mpr
  filter_upwards [avoid 0] with x hx
  filter_upwards [avoid 0] with y hy
  exact ⟨hx,hy⟩

theorem weighted_chart {f : Momentum → ℝ × ℝ → ℝ} {m : Momentum → ℝ} {B : ℝ}
    (hm : Continuous m) (hc : HasCompactSupport m) (hf : Measurable (Function.uncurry f))
    (hi : ∀ D, Integrable (f D) chartMeasure)
    (hb : ∀ D, (∫ x, ‖f D x‖ ∂chartMeasure) ≤ B) :
    Integrable (fun x : Momentum × ℝ × ℝ => m x.1 * f x.1 x.2) fullMeasure := by
  have hmeas := ((hm.measurable.comp (measurable_fst (β := ℝ × ℝ))).mul hf)
  apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall (fun D => (hi D).const_mul (m D)),?_⟩
  have hh : Integrable m := hm.integrable_of_hasCompactSupport hc
  refine (hh.norm.mul_const B).mono' ?_ ?_
  · exact (StronglyMeasurable.integral_prod_right
      (f := fun D x => ‖m D * f D x‖) hmeas.stronglyMeasurable.norm).aestronglyMeasurable
  filter_upwards with D
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  change (∫ x, ‖m D * f D x‖ ∂chartMeasure) ≤ ‖m D‖ * B
  simp only [norm_mul,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hb D) (norm_nonneg _)

theorem trial_integrable {d : Momentum → ℝ} (hd : Continuous d) (hc : HasCompactSupport d)
    (e : Arc) : Integrable (trialChart d e) fullMeasure := by
  have hN := weighted_chart hd hc (chartN_measurable e) (fun D => (chartN_test e D).1)
    (fun D => (N_one e D).trans ((N_le D).trans (mul_le_mul_of_nonneg_left (K_le D) zero_le_two)))
  have hc' : HasCompactSupport (fun D => (d D)^2) := by
    simp only [sq]
    exact hc.mul_right
  have hK := weighted_chart (hd.pow 2) hc' (chartK_measurable e) (fun D => (chartK_test e D).1)
    (fun D => (K_one e D).trans (K_le D))
  exact (((bareChart_integrable e).add (hN.const_mul 2)).add hK).congr
    (Eventually.of_forall fun x => (expand_trial d e x).symm)

end LZ
end Moat
