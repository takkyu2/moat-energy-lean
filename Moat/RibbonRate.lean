module

public import Moat.RibbonLimit
public import Moat.RibbonTail

/-! # A quantitative quadrature bound for the two leading radial profiles
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Ribbon

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber Tiles Atlas
variable {L : ℕ} [NeZero L] {K : Site L}
local notation "𝑽" => Moat.volume L
variable {α B ρ : ℝ} {f : Site L → ℝ}
set_option exponentiation.threshold 5000

open Chords
open Shear hiding Arc
open Drift hiding step
variable {u : ℝ × ℝ} {q k : Momentum} {a b r : ℝ}

variable {G : Momentum → ℝ → ℝ} {H : ℝ × ℝ → ℝ} {o : Bool}

theorem loss_le (hr : 0 ≤ r) (ha : 4*α ≤ r^2) (hB : 0 < B) (hg : minor G)
    (hi : Integrable (onChart G e) chartMeasure) :
    loss α B (onChart G e) ≤ 2*π*r + 4*π/B := by
  let I := Set.Ioo (0:ℝ) 1
  let small := (Set.Ioo (0:ℝ) r).indicator (fun _ => 2*π)
  have hs : Integrable small :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      ((integrableOn_const isCompact_Icc.measure_lt_top.ne).mono_set Set.Ioo_subset_Icc_self)
  have ht : IntegrableOn (fun _ => 4*π/B) I :=
    (integrableOn_const isCompact_Icc.measure_lt_top.ne).mono_set Set.Ioo_subset_Icc_self
  have hp : Integrable (omitted α B e G) chartMeasure :=
    (abs_integrable hi).indicator (outside_meas α B)
  rw [loss,←integral_indicator (outside_meas α B)]
  change (∫ u, omitted α B e G u ∂chartMeasure) ≤ _
  rw [integral_prod _ hp]
  refine (integral_mono_ae hp.integral_prod_left (hs.integrableOn.add ht) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    change (∫ t, omitted α B e G (z,t)) ≤ small z + 4*π/B
    by_cases hz' : z < r
    · rw [show small z = 2*π from Set.indicator_of_mem
        (show z ∈ Set.Ioo (0:ℝ) r from ⟨hz.1,hz'⟩) _]
      exact (discarded_angular hg e α B hz).trans (le_add_of_nonneg_right (by positivity))
    have hv := ha.trans (pow_le_pow_left₀ hr (le_of_not_gt hz') 2)
    exact (discarded_far hg e hB hz hv).trans
      (le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ => by positivity) _))
  · simp only [Pi.add_apply]
    rw [integral_add hs.integrableOn ht,setIntegral_const]
    have hp' : (∫ z in I, small z) ≤ 2*π*r := by
      refine (setIntegral_le_integral hs (Eventually.of_forall
        (fun _ => Set.indicator_nonneg (fun _ _ => by positivity) _))).trans_eq ?_
      unfold small
      rw [integral_indicator measurableSet_Ioo,setIntegral_const,
        Real.volume_real_Ioo,sub_zero,max_eq_left hr,smul_eq_mul,mul_comm]
    simpa [I,Real.volume_real_Ioo] using add_le_add hp' (le_refl (4*π/B))

theorem rate (h : Scale x L α B w) (hf : Accurate x α B w f G) (hg : minor G)
    (hi : ∀ e, Integrable (onChart G e) chartMeasure) (hr : 0 ≤ r) (ha : 4*α ≤ r^2) :
    |normAvg w f - total G| ≤ 8*(x^6*π) + 8*(2*π*r + 4*π/B) := by
  refine (compare h hf hi).trans (add_le_add le_rfl ?_)
  unfold deficit
  refine (sum_le_sum fun e _ => loss_le hr ha h.range hg (hi e)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  norm_num [Contour.Arc]

end Ribbon
end Moat
