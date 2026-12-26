module

public import Moat.OffsetSheet

/-! # Identification of the grid sites in a nonvanishing term of the offset integral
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

theorem sheet_value (hj : D ∈ plane w j) (e : Arc) (W : Site L → Site L → ℝ) (u : ℝ × ℝ) :
    sheet e w W (D,u) = grid e w (W j) u := by
  rw [sheet,sum_eq_single_of_mem j (mem_univ j),atom,mask,Set.indicator_of_mem hj,one_mul]
  intro i _ hi
  rw [atom,mask,Set.indicator_of_notMem (show D ∉ plane w i from fun hh => hi (unique hh hj)),
    zero_mul]

theorem sheet_hit (h : Scale x L α B w) (hz : u.1 ∈ Set.Ioo (0:ℝ) 1)
    (hW : ∀ j p, W j p ≠ 0 → Far α B w p) (hn : sheet e w W (D,u) ≠ 0) :
    ∃ j P, D ∈ plane w j ∧ Hit x L α B w e u P ∧ W j P ≠ 0 := by
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hn
  have hp : D ∈ plane w j := by
    by_contra hh
    apply hj
    rw [atom,mask,Set.indicator_of_notMem hh,zero_mul]
  rw [sheet_value hp] at hn
  obtain ⟨P,hP⟩ := grid_hit h hz (hW j) hn
  rw [hP.value] at hn
  exact ⟨j,P,hp,hP,right_ne_zero_of_mul hn⟩

theorem chart_inside : ∀ᵐ U ∂fullMeasure, U.2.1 ∈ Set.Ioo (0:ℝ) 1 :=
  Measure.quasiMeasurePreserving_snd.ae LZ.chart_inside

end Offset
end Moat
