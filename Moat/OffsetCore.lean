module

public import Moat.OffsetValue
public import Moat.OffsetBox

/-! # Loss from the angular, radial, and offset cuts tends to zero simultaneously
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

def inner (α B : ℝ) (U : Momentum × ℝ × ℝ) :=
  8*α ≤ U.2.1^2 ∧ |U.2.2| + 2*‖U.1‖ ≤ B/2

def outer (α B : ℝ) := {U | ¬ inner α B U}

theorem outer_meas (α B : ℝ) : MeasurableSet (outer α B) := by
  have h₁ : MeasurableSet {U : Momentum × ℝ × ℝ | 8*α ≤ U.2.1^2} :=
    measurableSet_le measurable_const (by fun_prop)
  have h₂ : MeasurableSet {U : Momentum × ℝ × ℝ | |U.2.2| + 2*‖U.1‖ ≤ B/2} :=
    measurableSet_le (by fun_prop) measurable_const
  exact (h₁.inter h₂).compl

def missing (α B : ℝ) (G : Arc → Momentum × ℝ × ℝ → ℝ) (e : Arc) :=
  ∫ U in outer α B, |G e U| ∂fullMeasure

theorem missing_zero {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {a b : ι → ℝ}
    (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l atTop)
    (hi : Integrable (G₁ e) fullMeasure) :
    Tendsto (fun n => missing (a n) (b n) G₁ e) l (𝓝 0) := by
  let f := fun n => (outer (a n) (b n)).indicator (fun U => |G₁ e U|)
  have hm (n) : Integrable (f n) fullMeasure :=
    hi.abs.indicator (outer_meas _ _)
  have ht : Tendsto (fun n => ∫ U, f n U ∂fullMeasure) l
      (𝓝 (∫ _ : Momentum × ℝ × ℝ, (0:ℝ) ∂fullMeasure)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun U => |G₁ e U|)
      (Eventually.of_forall fun n => (hm n).aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun U => ?_) hi.abs ?_
    · by_cases h : U ∈ outer (a n) (b n)
      · simp [f,h]
      simp [f,h]
    filter_upwards [chart_inside] with U hu
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ha.eventually (gt_mem_nhds (show 0 < U.2.1^2/8 by have := hu.1;positivity)),
      hb.eventually (eventually_ge_atTop (2*(|U.2.2|+2*‖U.1‖)))] with n hn hn'
    have h : inner (a n) (b n) U := ⟨by linarith,by linarith⟩
    exact (Set.indicator_of_notMem (show U ∉ outer (a n) (b n) from fun hh => hh h) _).symm
  simp only [f,integral_indicator (outer_meas _ _),integral_zero] at ht
  exact ht

end Offset
end Moat
