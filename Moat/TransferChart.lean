module

public import Moat.TransferSmooth
public import Moat.TransferPrice

/-! # Chart errors and cancellation of the singular diagonal in (ME4)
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

def rawChart (d : Momentum → ℝ) (b : Point → ℝ) (e : Arc) (x : Chart) :=
  Contour.density x.2.1 * raw x.1 (arc e x.2.1) x.2.2 (d x.1) (b (atArc e x))

def charge (d : Momentum → ℝ) (b : Point → ℝ) :=
  (∑ e, ∫ x, rawChart d b e x ∂fullMeasure) / (2*(2*π)^2)

theorem interior : ∀ᵐ x ∂fullMeasure, x.2.1 ∈ Set.Ioo (0:ℝ) 1 :=
  (Measure.ae_prod_iff_ae_ae (measurable_snd (measurable_fst measurableSet_Ioo))).mpr
    (Eventually.of_forall fun _ => chart_inside)

theorem scaled {D q : Momentum} {t : ℝ} (hc : 0 < cost q) (ha : 0 < a₀ D q t)
    (d ρ s : ℝ) :
    ρ * raw D q t d (s * optimal D q t d) = ρ * difference D q t d +
      2 * (Zsum D q t + d)^2 * (ρ * penalty D q t) * (s - 1)^2 := by
  rw [complete hc ha,show s * optimal D q t d - optimal D q t d =
    optimal D q t d * (s - 1) by ring,mul_pow,← mul_assoc (price _ _ _),weighted_optimal hc ha]
  ring

set_option maxHeartbeats 1000000 in
theorem excess (d : Momentum → ℝ) (φ : Point → ℝ) (e : Arc) :
    rawChart d (fun y => φ y * ideal d y) e =ᵐ[fullMeasure] fun x =>
      trialChart d e x + bill d e x * (φ (atArc e x) - 1)^2 := by
  filter_upwards [domain_ae e] with x hx
  have hc : 0 < cost (arc e x.2.1) := cost_at hx
  have ha : 0 < a₀ x.1 (arc e x.2.1) x.2.2 := a₀_at hx
  simp only [rawChart,ideal,atArc,trialChart,bill,penaltyChart]
  exact scaled hc ha (d x.1) (Contour.density x.2.1) (φ (x.1,arc e x.2.1,x.2.2))

theorem zero_integrable {d : Momentum → ℝ} (hd : Profile d) (e : Arc) :
    Integrable (rawChart d 0 e) fullMeasure := by
  have he := excess d (fun _ => 0) e
  simp only [zero_mul,zero_sub,neg_sq,one_pow,mul_one] at he
  exact ((hd.test e).add (bill_integrable hd e)).congr he.symm

theorem lower {d : Momentum → ℝ} {b : Point → ℝ} (hd : Profile d)
    (hi : ∀ e, Integrable (rawChart d b e) fullMeasure) :
    B₂ ≤ charge d b := by
  refine (minimum hd.test).2.trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro e _
  refine integral_mono_ae (hd.test e) (hi e) ?_
  filter_upwards [domain_ae e,interior] with x hx hy
  exact mul_le_mul_of_nonneg_left
    (minimize (cost_at hx) (a₀_at hx) _ _).2 (density_pos hy).le
end Transfer
end Moat
