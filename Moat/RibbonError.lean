module

public import Moat.RibbonEnvelope
public import Moat.RibbonCore

/-! # Uniform error on retained cells and exact control by the missing part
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

def outside (α B : ℝ) := {u | ¬inside α B u}

theorem outside_meas (α B : ℝ) : MeasurableSet (outside α B) :=
  ((measurableSet_le measurable_const (measurable_fst.pow_const (2:ℕ))).inter
    (measurableSet_le (show Measurable (fun u : ℝ × ℝ => |u.2|) by fun_prop) measurable_const)).compl

def loss (α B : ℝ) (H : ℝ × ℝ → ℝ) :=
  ∫ u in outside α B, |H u| ∂chartMeasure

def Accurate (x α B w : ℝ) (f : Site L → ℝ) (G : Momentum → ℝ → ℝ) : Prop :=
  (∀ K, f K ≠ 0 → Far α B w K) ∧
  ∀ ⦃e u K⦄, Hit x L α B w e u K →
    |f K| ≤ 1/x^10 ∧ |f K - G (arc e u.1) u.2| ≤ x^10

theorem on_hit (h : Hit x L α B w e u K) (hf : Accurate x α B w f G) :
    |grid e w f u - onChart G e u| ≤ x^6 * envelope 1 u := by
  obtain ⟨hm,he⟩ := hf.2 h
  have hx := h.pos
  let R := J (arc e u.1)/J (point e w u)
  have hr : |(R-1)*f K| ≤ x^10 := by
    rw [abs_mul]
    refine (mul_le_mul h.ratio hm (abs_nonneg _) (by positivity)).trans ?_
    rw [show x^390 * (1/x^10) = x^380 by field_simp]
    exact h.mono
  have ht : |u.2| ≤ 2/x := h.strip.trans (by linarith only [h.bound,show 2/x=2*(1/x) by ring])
  refine le_trans ?_ (scaled_envelope h.toSmall ht)
  rw [h.value,onChart,mul_assoc,←mul_sub,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (density_bound h.base)).trans ?_
  rw [show R*f K-G (arc e u.1) u.2 = (R-1)*f K + (f K - G (arc e u.1) u.2) by ring]
  exact (abs_add_le ..).trans (by linarith only [hr,he])

theorem cell_error_bound (h : Scale x L α B w) (hf : Accurate x α B w f G) (e : Arc)
    (hz : u.1 ∈ Set.Ioo (0:ℝ) 1) :
    |grid e w f u - onChart G e u| ≤ x^6 * envelope 1 u +
      (outside α B).indicator (fun v => |onChart G e v|) u := by
  have hn : 0 ≤ (outside α B).indicator (fun v => |onChart G e v|) u :=
    Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
  by_cases hh : ∃ K, Hit x L α B w e u K
  · obtain ⟨K,hK⟩ := hh
    exact (on_hit hK hf).trans (le_add_of_nonneg_right hn)
  have ho : u ∈ outside α B := fun hu => hh (core_hit h e hz hu)
  have hg : grid e w f u = 0 := by_contra fun ht => hh (grid_hit h hz hf.1 ht)
  rw [hg,zero_sub,abs_neg,Set.indicator_of_mem ho]
  exact le_add_of_nonneg_left (by unfold envelope; positivity)

end Ribbon
end Moat
