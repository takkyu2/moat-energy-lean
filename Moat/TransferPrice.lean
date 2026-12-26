module

public import Moat.TransferSquare
public import Moat.ProfilePenalty
public import Moat.ProfileDense

/-! # Absolute convergence of the four-leg transfer with optimal uncut coefficient
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Transfer

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open scoped ContDiff
open LZ

theorem weighted_optimal {D q : Momentum} {t : ℝ} (hc : 0 < cost q)
    (ha : 0 < a₀ D q t) (d : ℝ) :
    price D q t * (optimal D q t d)^2 = 2 * (Zsum D q t + d)^2 * penalty D q t := by
  have hp := a₁_pos D hc t
  rw [price,optimal,penalty]
  field_simp
  rw [a₁]
  ring

def bill (d : Momentum → ℝ) (e : Arc) (x : Momentum × ℝ × ℝ) :=
  2 * (Zsum x.1 (arc e x.2.1) x.2.2 + d x.1)^2 * penaltyChart e x

theorem bill_integrable {d : Momentum → ℝ} (hd : Profile d) (e : Arc) :
    Integrable (bill d e) fullMeasure := by
  obtain ⟨B,hB⟩ := hd.2.1.exists_bound_of_continuous hd.1.continuous
  have hm : Measurable (bill d e) := by
    have ha := (continuous_arc e).measurable
    have hv := hd.1.continuous.measurable
    have hp := penaltyChart_measurable e
    unfold bill Zsum Z radial moved shift grad cost J
    fun_prop
  refine ((penaltyChart_integrable e).norm.const_mul (2*(2+B)^2)).mono'
    hm.aestronglyMeasurable ?_
  have hh : ∀ᵐ x ∂fullMeasure, x.2.1 ∈ Set.Ioo (0:ℝ) 1 :=
    (Measure.ae_prod_iff_ae_ae (measurable_snd (measurable_fst measurableSet_Ioo))).mpr
      (Eventually.of_forall fun _ => chart_inside)
  filter_upwards [hh] with x hx
  have hc := cost_inside e _ hx
  have h : |Zsum x.1 (arc e x.2.1) x.2.2 + d x.1| ≤ 2+B := (abs_add_le (Zsum x.1 (arc e x.2.1) x.2.2) (d x.1)).trans
    (add_le_add (by rw [abs_of_pos (Zsum_pos _ hc _)];exact Zsum_le _ hc _)
      (show |d x.1| ≤ B by simpa using hB x.1))
  rw [bill,norm_mul,Real.norm_eq_abs (2*_ ^ 2 : ℝ),abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2) zero_le_two) (norm_nonneg _)

end Transfer
end Moat
