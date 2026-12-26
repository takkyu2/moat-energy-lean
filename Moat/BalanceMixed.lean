module

public import Moat.BalanceDelta
public import Moat.BalanceReflect

/-! # The exchange and normal response with the massive denominator
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Balance

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ
variable {a b t : ℝ} {q : Momentum}

def mixed (D q : Momentum) (t d : ℝ) :=
  ((Zsum D q t + d)^2 - ((Z q t)^2 + (Z q (moved D q t))^2)) / a₁ D q t

def mixedChart (d : Momentum → ℝ) (e : Arc) (x : Chart) :=
  Contour.density x.2.1 * mixed x.1 (arc e x.2.1) x.2.2 (d x.1)

theorem mixed_eq {D : Momentum} (hc : 0 < cost q) (ha : 0 < a₀ D q t) (d : ℝ) :
    mixed D q t d = difference D q t d +
      2 * (Z q t)^2 * penalty D q t + 2 * (Z q (moved D q t))^2 * penalty D q t := by
  have hh := a₁_pos D hc t
  rw [mixed,difference,penalty]
  field_simp
  rw [a₁]
  ring

set_option maxHeartbeats 1000000 in
theorem mixed_ae (d : Momentum → ℝ) (e : Arc) :
    mixedChart d e =ᵐ[fullMeasure] fun x =>
      trialChart d e x + loss e x + loss e (reflect e x) := by
  filter_upwards [Transfer.domain_ae e] with x hx
  have hc : 0 < cost (arc e x.2.1) := Transfer.cost_at hx
  have ha : 0 < a₀ x.1 (arc e x.2.1) x.2.2 := Transfer.a₀_at hx
  rw [mixedChart,mixed_eq hc ha,trialChart,loss,loss,reflect_penalty]
  simp only [reflect,penaltyChart]
  ring

theorem reflected (e : Arc) :
    Integrable (fun x => loss e (reflect e x)) fullMeasure ∧
      (∫ x, loss e (reflect e x) ∂fullMeasure) = ∫ x, loss e x ∂fullMeasure := by
  have h := reflect_preserving e
  refine ⟨h.integrable_comp_of_integrable (loss_integrable e),?_⟩
  rw [← integral_map h.measurable.aemeasurable (by rw [h.map_eq];exact (loss_integrable e).1),
    h.map_eq]

theorem mixed_integrable {d : Momentum → ℝ} (hd : ∀ e, Integrable (trialChart d e) fullMeasure)
    (e : Arc) : Integrable (mixedChart d e) fullMeasure :=
  (((hd e).add (loss_integrable e)).add (reflected e).1).congr (mixed_ae d e).symm

theorem mixed_integral {d : Momentum → ℝ} (hd : ∀ e, Integrable (trialChart d e) fullMeasure)
    (e : Arc) :
    (∫ x, mixedChart d e x ∂fullMeasure) =
      (∫ x, trialChart d e x ∂fullMeasure) + 2*(∫ x, loss e x ∂fullMeasure) := by
  rw [integral_congr_ae (mixed_ae d e),integral_add (f := fun x => trialChart d e x + loss e x)
    ((hd e).add (loss_integrable e))
    (reflected e).1,integral_add (hd e) (loss_integrable e),(reflected e).2]
  ring

end Balance
end Moat
