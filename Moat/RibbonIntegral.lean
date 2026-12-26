module

public import Moat.RibbonError

/-! # Comparison with the integrated continuum chart and its missing mass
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

open Chords Shear
open Drift hiding step
variable {u : ℝ × ℝ} {q k : Momentum} {a b r : ℝ}

variable {G : Momentum → ℝ → ℝ} {H : ℝ × ℝ → ℝ} {o : Bool}

def normAvg (w : ℝ) (f : Site L → ℝ) := (∑ K, f K)/(w*𝑽)
def total (G : Momentum → ℝ → ℝ) := ∑ e : Arc, ∫ u, onChart G e u ∂chartMeasure
def deficit (α B : ℝ) (G : Momentum → ℝ → ℝ) := ∑ e : Arc, loss α B (onChart G e)

theorem abs_integrable (hi : Integrable H chartMeasure) :
    Integrable (fun u => |H u|) chartMeasure := hi.abs

theorem one_integral (h : Scale x L α B w) (hf : Accurate x α B w f G)
    (hi : Integrable (onChart G e) chartMeasure) :
    |(∫ u, grid e w f u ∂chartMeasure) - ∫ u, onChart G e u ∂chartMeasure| ≤
      x^6*π + loss α B (onChart G e) := by
  have hm := ((envelope_test (show (0:ℝ) < 1 by norm_num)).1.const_mul (x^6))
  have hn := (abs_integrable hi).indicator (outside_meas α B)
  rw [←integral_sub (grid_integrable e h.width f) hi,←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hm.add hn) ?_).trans_eq ?_
  · filter_upwards [chart_inside] with u hu
    rw [Real.norm_eq_abs]
    exact cell_error_bound h hf e hu
  · simp only [Pi.add_apply]
    rw [integral_add hm hn,integral_const_mul,(envelope_test (by norm_num : (0:ℝ) < 1)).2,
      Real.sqrt_one,div_one,integral_indicator (outside_meas α B)]
    rfl

theorem compare (h : Scale x L α B w) (hf : Accurate x α B w f G)
    (hi : ∀ e, Integrable (onChart G e) chartMeasure) :
    |normAvg w f - total G| ≤ 8*(x^6*π) + deficit α B G := by
  rw [normAvg,coarea h.mesh hf.1,total,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun e _ => one_integral h hf (hi e)).trans_eq ?_)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  norm_num [deficit,Contour.Arc]

end Ribbon
end Moat
