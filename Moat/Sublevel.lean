module

public import Moat.LZMeasure

/-! # Two-particle sublevel sets in the principal Brillouin zone
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour MeasureTheory

namespace LZ

local notation "𝕍" => MeasureTheory.volume

def radius (q k : Momentum) := √(h₂ (Q-q) k)

def sublevel (q : Momentum) (s : ℝ) := zone ∩ {k | radius q k ≤ s}

def area (q : Momentum) (s : ℝ) := MeasureTheory.volume.real (sublevel q s)

theorem radius_continuous (q : Momentum) : Continuous (radius q) := by
  unfold radius h₂ g
  fun_prop

theorem radius_sq (q k : Momentum) :
    radius q k ^ 2 = g k ^ 2 + g (Q-q-k) ^ 2 := sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem radius_nonneg (q k : Momentum) : 0 ≤ radius q k := sqrt_nonneg _

theorem g_sq_le (k : Momentum) : (g k)^2 ≤ 9 := by
  have h₁ := neg_one_le_cos k.1
  have h₂ := neg_one_le_cos k.2
  have h₃ := cos_le_one k.1
  have h₄ := cos_le_one k.2
  unfold g
  nlinarith

theorem radius_le (q k : Momentum) : radius q k ≤ 8 := by
  rw [radius,h₂,sqrt_le_left (by norm_num)]
  linarith [g_sq_le k,g_sq_le (Q-q-k)]

theorem radius_legs (q k : Momentum) :
    |g k| ≤ radius q k ∧ |g (Q-q-k)| ≤ radius q k := by
  constructor
  · apply le_sqrt_of_sq_le
    rw [sq_abs,h₂]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · apply le_sqrt_of_sq_le
    rw [sq_abs,h₂]
    exact le_add_of_nonneg_left (sq_nonneg _)

theorem sublevel_measurable (q : Momentum) (s : ℝ) : MeasurableSet (sublevel q s) :=
  zone_compact.measurableSet.inter (measurableSet_le (radius_continuous q).measurable measurable_const)

theorem sublevel_finite (q : Momentum) (s : ℝ) :
    (𝕍 : Measure Momentum) (sublevel q s) ≠ ⊤ :=
  (lt_of_le_of_lt (measure_mono Set.inter_subset_left) zone_compact.measure_lt_top).ne

theorem area_mono (q : Momentum) : Monotone (area q) :=
  fun _ b h => measureReal_mono (fun _ hx => ⟨hx.1,le_trans hx.2 h⟩) (sublevel_finite q b)

theorem area_bound (q : Momentum) (s : ℝ) : area q s ≤ MeasureTheory.volume.real zone :=
  measureReal_mono Set.inter_subset_left zone_compact.measure_lt_top.ne

theorem area_nonneg (q : Momentum) (s : ℝ) : 0 ≤ area q s := measureReal_nonneg

end LZ
end Moat
