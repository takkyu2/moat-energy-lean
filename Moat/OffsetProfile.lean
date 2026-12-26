module

public import Moat.OffsetArea
public import Moat.BalanceValue

/-! # Uniform bounds on a fixed smooth response away from the two axes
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

variable {d : Momentum → ℝ} {C C' : ℝ}
open scoped ContDiff

structure Tame (C : ℝ) (d : Momentum → ℝ) : Prop where
  one : 1 ≤ C
  bound : ∀ D, |d D| ≤ C
  change : ∀ D v, |d D-d v| ≤ C*‖D-v‖
  support : ∀ D, d D ≠ 0 → ‖D‖ ≤ C
  apart : ∀ D, d D ≠ 0 → 1 ≤ C*|D.1|

theorem Tame.mono (hd : Tame C d) (hC : C ≤ C') : Tame C' d where
  one := hd.one.trans hC
  bound D := (hd.bound D).trans hC
  change D v := (hd.change D v).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  support D h := (hd.support D h).trans hC
  apart D h := (hd.apart D h).trans (mul_le_mul_of_nonneg_right hC (abs_nonneg _))

theorem tame (hd : Profile d) : ∃ C, Tame C d := by
  obtain ⟨a,ha⟩ := hd.2.1.exists_bound_of_continuous hd.1.continuous
  obtain ⟨b,hb⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hd.2.1 hd.1 (by simp)
  have hc : IsCompact (tsupport d) := hd.2.1
  obtain ⟨c,hc'⟩ := hc.bddAbove_image continuous_norm.continuousOn
  have hm : ContinuousOn (fun D : Momentum => 1/|D.1|) (tsupport d) :=
    continuousOn_const.div continuous_fst.abs.continuousOn
      (fun D h => abs_ne_zero.mpr (hd.2.2 h).1)
  obtain ⟨r,hr⟩ := hc.bddAbove_image hm
  let C := max (max 1 a) (max (b : ℝ) (max c r))
  have hC : 1 ≤ C ∧ a ≤ C ∧ (b : ℝ) ≤ C ∧ c ≤ C ∧ r ≤ C := by
    unfold C; simp only [le_max_iff]; grind
  refine ⟨C,hC.1,fun D => ?_,fun D v => ?_,fun D h => ?_,fun D h => ?_⟩
  · rw [←Real.norm_eq_abs]
    exact (ha D).trans hC.2.1
  · rw [←Real.norm_eq_abs,←dist_eq_norm,←dist_eq_norm]
    exact (hb.dist_le_mul D v).trans (mul_le_mul_of_nonneg_right hC.2.2.1 dist_nonneg)
  · exact (hc' (Set.mem_image_of_mem _ (subset_tsupport d h))).trans hC.2.2.2.1
  have ht : D ∈ tsupport d := subset_tsupport d h
  exact (div_le_iff₀ (abs_pos.mpr (hd.2.2 ht).1)).mp
    ((hr (Set.mem_image_of_mem _ ht)).trans hC.2.2.2.2)

end Offset
end Moat
