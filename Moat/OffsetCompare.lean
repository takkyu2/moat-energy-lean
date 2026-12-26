module

public import Moat.OffsetCore

/-! # A comparison theorem for the double sum and its continuum limit
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Offset

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber Tiles Atlas Ribbon
variable {L : ℕ} [NeZero L] {K : Site L}
local notation "𝑽" => Moat.volume L
variable {α B ρ : ℝ} {f : Site L → ℝ}
set_option exponentiation.threshold 5000

open Chords
open Shear hiding Arc
open Drift hiding step radial
variable {u : ℝ × ℝ} {q k : Momentum} {a b c d r m : ℝ}

variable {G : Momentum → ℝ → ℝ} {H : ℝ × ℝ → ℝ} {o : Bool}

variable {j i P : Site L} {D v : Momentum} {U : Momentum × ℝ × ℝ}
variable {W : Site L → Site L → ℝ}

variable {G₁ : Arc → Momentum × ℝ × ℝ → ℝ}

def integral (G : Arc → Momentum × ℝ × ℝ → ℝ) :=
  (∑ e : Arc, ∫ U, G e U ∂fullMeasure)/(2*π)^2

def error (x α B : ℝ) (G : Arc → Momentum × ℝ × ℝ → ℝ) :=
  (∑ e, (64*x^3 + missing α B G e))/(2*π)^2

def matchesOn (x α B w : ℝ) (W : Site L → Site L → ℝ) (G : Arc → Momentum × ℝ × ℝ → ℝ) :=
  ∀ (e : Arc) (U : Momentum × ℝ × ℝ), U.2.1 ∈ Set.Ioo (0:ℝ) 1 →
    (U ∈ box x ∧ |sheet e w W U - G e U| ≤ x^18) ∨
    (U ∈ outer α B ∧ sheet e w W U = 0)

theorem sheet_diff (h : Scale x L α B w) (hm : matchesOn x α B w W G₁)
    (hi : Integrable (G₁ e) fullMeasure) :
    |(∫ U, sheet e w W U ∂fullMeasure) - ∫ U, G₁ e U ∂fullMeasure| ≤
      64*x^3 + missing α B G₁ e := by
  obtain ⟨ha,he⟩ := allowance_test h.pos
  have hb : Integrable ((outer α B).indicator (fun U => |G₁ e U|)) fullMeasure :=
    hi.abs.indicator (outer_meas _ _)
  rw [←integral_sub (sheet_test e h.width W).1 hi,←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (ha.add hb) ?_).trans_eq ?_
  · filter_upwards [chart_inside] with U hz
    simp only [Real.norm_eq_abs,Pi.add_apply,allowance]
    rcases hm e U hz with ⟨hU,hc⟩|⟨hU,hc⟩
    · rw [Set.indicator_of_mem hU]
      exact hc.trans (le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => abs_nonneg _) _))
    rw [Set.indicator_of_mem hU,hc,zero_sub,abs_neg]
    exact le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ => by positivity) _)
  simp only [Pi.add_apply]
  rw [integral_add ha hb,he,integral_indicator (outer_meas _ _)]
  rfl

theorem compare (h : Scale x L α B w) (hW : ∀ j p, W j p ≠ 0 → Far α B w p)
    (hm : matchesOn x α B w W G₁) (hi : ∀ e, Integrable (G₁ e) fullMeasure) :
    |avg w W - integral G₁| ≤ error x α B G₁ := by
  rw [double_sum h hW,integral,error,←sub_div,abs_div,abs_of_nonneg (sq_nonneg (2*π)),
    ←sum_sub_distrib]
  exact div_le_div_of_nonneg_right
    ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun e _ => sheet_diff h hm (hi e))) (sq_nonneg _)

theorem error_zero {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {a b r : ι → ℝ}
    (hx : Tendsto r l (𝓝 0)) (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l atTop)
    (hi : ∀ e, Integrable (G₁ e) fullMeasure) :
    Tendsto (fun n => error (r n) (a n) (b n) G₁) l (𝓝 0) := by
  have hh := (tendsto_finsetSum univ fun e _ => ((hx.pow 3).const_mul 64).add
    (missing_zero ha hb (hi e))).div_const ((2*π)^2)
  simpa [error] using hh

end Offset
end Moat
