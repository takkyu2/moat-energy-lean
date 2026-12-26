module

public import Moat.RibbonIntegral

/-! # Removal of both chart cutoffs for an absolutely integrable coefficient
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

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {a b : ι → ℝ}

theorem loss_zero (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l atTop)
    (hi : Integrable H chartMeasure) :
    Tendsto (fun n => loss (a n) (b n) H) l (𝓝 0) := by
  let f := fun n => (outside (a n) (b n)).indicator (fun u => |H u|)
  have hm (n) : Integrable (f n) chartMeasure :=
    (abs_integrable hi).indicator (outside_meas _ _)
  have ht : Tendsto (fun n => ∫ u, f n u ∂chartMeasure) l
      (𝓝 (∫ _ : ℝ × ℝ, (0:ℝ) ∂chartMeasure)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => |H u|)
      (Eventually.of_forall fun n => (hm n).aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun u => ?_) (abs_integrable hi) ?_
    · by_cases h : u ∈ outside (a n) (b n)
      · simp [f,h]
      simp [f,h]
    filter_upwards [chart_inside] with u hu
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ha.eventually (gt_mem_nhds (show 0 < u.1^2/4 by have := hu.1;positivity)),
      hb.eventually (eventually_ge_atTop (2*|u.2|))] with n hn hn'
    have h : inside (a n) (b n) u := ⟨by linarith,by linarith⟩
    exact (Set.indicator_of_notMem (show u ∉ outside (a n) (b n) from fun hh => hh h) _).symm
  simp only [f,integral_indicator (outside_meas _ _),integral_zero] at ht
  exact ht

theorem deficit_zero (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l atTop)
    (hi : ∀ e, Integrable (onChart G e) chartMeasure) :
    Tendsto (fun n => deficit (a n) (b n) G) l (𝓝 0) := by
  simpa only [sum_const_zero,deficit] using
    tendsto_finsetSum univ (fun e _ => loss_zero ha hb (hi e))

end Ribbon
end Moat
