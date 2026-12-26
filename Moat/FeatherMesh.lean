module

public import Moat.FeatherSheet

/-! # Disjoint offset cells and exact normalization of the weighted row square
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Feather

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber Tiles Atlas Ribbon
variable {L : ℕ} [NeZero L]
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

open Offset

def sample (w : ℝ) (f : Site L → ℝ) (D : Momentum) := ∑ j, mask w j D*f j

theorem sample_value (hj : D ∈ Offset.plane w j) (f : Site L → ℝ) :
    sample w f D = f j := by
  rw [sample,sum_eq_single_of_mem j (mem_univ j),mask,Set.indicator_of_mem hj,one_mul]
  intro i _ hi
  rw [mask,Set.indicator_of_notMem (show D ∉ Offset.plane w i from fun hh =>
    hi (Offset.unique hh hj)),zero_mul]

theorem sample_off (he : ¬∃ j : Site L, D ∈ Offset.plane w j) (f : Site L → ℝ) :
    sample w f D = 0 := by
  unfold sample
  refine sum_eq_zero fun j _ => ?_
  rw [mask,Set.indicator_of_notMem (show D ∉ Offset.plane w j from fun h => he ⟨j,h⟩),zero_mul]

theorem sample_integral (hw : 0 < w) (f : Site L → ℝ) :
    Integrable (sample w f) ∧ (∫ D, sample w f D) = Offset.weight L w * ∑ j, f j := by
  have hi (j : Site L) (_ : j ∈ univ) := (mask_test hw j).1.mul_const (f j)
  refine ⟨integrable_finsetSum _ hi,?_⟩
  unfold sample
  rw [integral_finsetSum _ hi,mul_sum]
  exact sum_congr rfl fun j _ => by rw [integral_mul_const,(mask_test hw j).2]

def row (w : ℝ) (W : Site L → Site L → ℝ) (j : Site L) := normAvg w (W j)

theorem assemble (h : Scale x L α B w) (hW : ∀ j P, W j P ≠ 0 → Far α B w P)
    (D : Momentum) :
    ∑ e, ∫ u, sheet e w W (D,u) ∂chartMeasure = sample w (row w W) D := by
  have he (e : Arc) : (∫ u, sheet e w W (D,u) ∂chartMeasure) =
      ∑ j, mask w j D * ∫ u, grid e w (W j) u ∂chartMeasure := by
    unfold sheet Offset.atom
    rw [integral_finsetSum _ (fun j _ => (grid_integrable e h.width (W j)).const_mul
      (mask w j D))]
    simp_rw [integral_const_mul]
  simp_rw [he]
  rw [sum_comm]
  simp only [sample,row,←mul_sum,←coarea h.mesh (hW _),normAvg]

def loadRow (w : ℝ) (f : Site L → ℝ) (j : Site L) :=
  (f j)^2*(1+‖location w j‖)

def expense (w : ℝ) (f : Site L → ℝ) := (∑ j, loadRow w f j)/(w^2*𝑽)

theorem normalization (hw : 0 < w) (f : Site L → ℝ) :
    (∫ D, sample w (loadRow w f) D)/(2*π)^2 = expense w f := by
  rw [(sample_integral hw _).2,Offset.weight,expense]
  field_simp

theorem separate (w : ℝ) (f : Site L → ℝ) (D : Momentum) :
    sample w (loadRow w f) D =
      (sample w f D)^2*(1+sample w (fun j : Site L => ‖location w j‖) D) := by
  by_cases he : ∃ j : Site L, D ∈ Offset.plane w j
  · obtain ⟨j,hj⟩ := he
    simp only [sample_value hj,loadRow]
  simp [sample_off he]

end Feather
end Moat
