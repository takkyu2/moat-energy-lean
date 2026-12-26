module

public import Moat.OffsetMixed

/-! # Comparing distances in angular cells and in the chord metric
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

variable {d : Momentum → ℝ}

variable {l k p : Site L} {C t₀ δ τ : ℝ}
local notation "𝑺" => Duet.tip L

theorem land_gap (P : Site L) : ‖land P‖ ≤ 12*gap P 0 + 2*Atlas.step L := by
  have hh (i : ZMod L) : |actual i| ≤ 12*stepDist i 0 + 2*Atlas.step L := by
    linarith only [Shear.recover i,actual_close i,abs_sub_abs_le_abs_sub (actual i) (node i)]
  rw [Prod.norm_def,land,Real.norm_eq_abs,Real.norm_eq_abs]
  change max |actual P.1| |actual P.2| ≤ 12*(stepDist P.1 0+stepDist P.2 0)+2*Atlas.step L
  apply max_le <;> linarith only [hh P.1,hh P.2,step_nonneg P.1 0,step_nonneg P.2 0]

theorem gap_land (P : Site L) : gap P 0 ≤ 4*‖land P‖ := by
  have hh (i : ZMod L) : stepDist i 0 ≤ 2*|actual i| := by
    rw [stepDist,←(actual_trig i).1,←(actual_trig i).2,
      show Chords.c (0:ZMod L) = 1 by simp [Chords.c,angle],
      show Chords.s (0:ZMod L) = 0 by simp [Chords.s,angle]]
    have h₁ := abs_cos_sub_cos_le (actual i) 0
    have h₂ := abs_sin_sub_sin_le (actual i) 0
    rw [cos_zero,sub_zero] at h₁
    rw [sin_zero,sub_zero,sub_zero] at h₂
    rw [sub_zero]
    linarith only [h₁,h₂]
  have hx : |actual P.1| ≤ ‖land P‖ := dx_le (land P)
  have hy : |actual P.2| ≤ ‖land P‖ := dy_le (land P)
  change stepDist P.1 0 + stepDist P.2 0 ≤ _
  linarith only [hh P.1,hh P.2,hx,hy]

omit [NeZero L] in
theorem global_gap (P k : Site L) : gap P k ≤ 8 := by
  have hh (i j : ZMod L) : stepDist i j ≤ 4 := by
    unfold stepDist
    linarith only [abs_sub (Chords.c i) (Chords.c j),abs_sub (Chords.s i) (Chords.s j),
      c_range i,c_range j,s_range i,s_range j]
  exact (add_le_add (hh P.1 k.1) (hh P.2 k.2)).trans (by norm_num)

theorem outgoing_gap (P j : Site L) : gap j 0 ≤ 2*gap (other P j) (-P) := by
  have ht := gap_shift (other P j) (-P) P
  rw [neg_add_cancel,show other P j+P = -j by unfold other;abel,Cloud.gap_neg] at ht
  exact ht

end Offset
end Moat
