module

public import Moat.BalsaResult

/-! # Convergence of the missing portion of a signed chart integral
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cress
open Contour LZ Tiles Ribbon Chords
open Shear hiding Arc
open Drift hiding step radial
variable {L : ℕ} [NeZero L] {K P v ζ : Site L} {o i : Bool}
    {x w α B p r t a b c d : ℝ} {q k m : Momentum}
set_option exponentiation.threshold 5000

open MeasureTheory Fiber
variable {e : Contour.Arc} {u : ℝ × ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑭" => Balsa.finite
local notation "𝑸" => Contour.arc e (Prod.fst u)
local notation "𝒕" => radialIndex w K
local notation "𝑯" => Hit x L (p^6) (1/p) w e u K
local notation "𝑶" => Loam.cut p w

def missing (p : ℝ) := Ribbon.outside (p^6) (1/p) ∪ {u : ℝ × ℝ | |u.2| ≤ 2*p^6}

theorem measurable (p : ℝ) : MeasurableSet (missing p) :=
  (outside_meas ..).union (measurableSet_le
    (show Measurable (fun u : ℝ × ℝ => |u.2|) by fun_prop) measurable_const)

def loss (p : ℝ) (H : ℝ × ℝ → ℝ) :=
  ∫ u in missing p, |H u| ∂chartMeasure

def deficit (p : ℝ) (G : Momentum → ℝ → ℝ) :=
  ∑ e : Contour.Arc, loss p (onChart G e)

theorem eventually_present (hz : u.1 ∈ Set.Ioo (0:ℝ) 1) (ht : u.2 ≠ 0) :
    ∀ᶠ p in 𝓝[>] (0:ℝ), u ∉ missing p := by
  have ha : Tendsto (fun p : ℝ => p^6) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using h.pow 6
  have hb : Tendsto (fun p : ℝ => 1/p) (𝓝[>] 0) atTop := by
    simpa only [one_div] using (tendsto_inv_nhdsGT_zero (𝕜:=ℝ))
  filter_upwards [ha.eventually (gt_mem_nhds (show 0 < u.1^2/4 by have := hz.1;positivity)),
    ha.eventually (gt_mem_nhds (show 0 < |u.2|/2 by have := abs_pos.mpr ht;positivity)),
    hb.eventually (eventually_ge_atTop (2*|u.2|))] with p h₁ h₂ h₃
  rintro (ho|ho)
  · exact ho ⟨by linarith,by linarith⟩
  exact not_le_of_gt (by linarith only [h₂] : 2*p^6 < |u.2|) ho

theorem vanish {H : ℝ × ℝ → ℝ} (hi : Integrable H chartMeasure) :
    Tendsto (fun p => loss p H) (𝓝[>] 0) (𝓝 0) := by
  let f := fun p => (missing p).indicator (fun u => |H u|)
  have hm (p) : Integrable (f p) chartMeasure :=
    (abs_integrable hi).indicator (measurable p)
  have ht : Tendsto (fun p => ∫ u, f p u ∂chartMeasure) (𝓝[>] 0)
      (𝓝 (∫ _ : ℝ × ℝ, (0:ℝ) ∂chartMeasure)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => |H u|)
      (Eventually.of_forall fun p => (hm p).aestronglyMeasurable)
      (Eventually.of_forall fun p => Eventually.of_forall fun u => ?_) (abs_integrable hi) ?_
    · by_cases hh : u ∈ missing p <;> simp [f,hh]
    have hu : ∀ᵐ u ∂chartMeasure, u.2 ≠ 0 := Measure.quasiMeasurePreserving_snd.ae (avoid 0)
    filter_upwards [chart_inside,hu] with u h₁ h₂
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_present h₁ h₂] with p hp
    exact (Set.indicator_of_notMem hp _).symm
  simp only [f,integral_indicator (measurable _),integral_zero] at ht
  exact ht

theorem zero {G : Momentum → ℝ → ℝ} (hi : ∀ e, Integrable (onChart G e) chartMeasure) :
    Tendsto (fun p => deficit p G) (𝓝[>] 0) (𝓝 0) := by
  simpa only [sum_const_zero,deficit] using tendsto_finsetSum univ (fun e _ => vanish (hi e))

end Cress
end Moat
