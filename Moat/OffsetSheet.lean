module

public import Moat.OffsetArea

/-! # Exact double sum for the offset plane and the normal charts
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

def mask (w : ℝ) (j : Site L) := (plane w j).indicator (fun _ => (1:ℝ))

def atom (e : Arc) (w : ℝ) (f : Site L → ℝ) (j : Site L) (u : Momentum × ℝ × ℝ) :=
  mask w j u.1 * grid e w f u.2

def sheet (e : Arc) (w : ℝ) (W : Site L → Site L → ℝ) (u : Momentum × ℝ × ℝ) :=
  ∑ j, atom e w (W j) j u

theorem mask_test (hw : 0 < w) (j : Site L) : Integrable (mask w j) ∧
    (∫ D, mask w j D) = weight L w := by
  refine ⟨(integrable_indicator_iff (plane_meas _ _)).mpr
    (integrableOn_const (plane_finite hw j)),?_⟩
  rw [mask,integral_indicator (plane_meas _ _),setIntegral_const,smul_eq_mul,area hw,mul_one]

theorem atom_test (e : Arc) (hw : 0 < w) (f : Site L → ℝ) (j : Site L) :
    Integrable (atom e w f j) fullMeasure ∧
    (∫ u, atom e w f j u ∂fullMeasure) = weight L w * ∫ u, grid e w f u ∂chartMeasure := by
  have hi : Integrable (atom e w f j) fullMeasure :=
    (mask_test hw j).1.mul_prod (grid_integrable e hw f)
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  simp only [atom,integral_const_mul,integral_mul_const,(mask_test hw j).2]

theorem sheet_test (e : Arc) (hw : 0 < w) (W : Site L → Site L → ℝ) :
    Integrable (sheet e w W) fullMeasure ∧
    (∫ u, sheet e w W u ∂fullMeasure) = weight L w * ∑ j, ∫ u, grid e w (W j) u ∂chartMeasure := by
  have hi (j) (_ : j ∈ univ) := (atom_test e hw (W j) j).1
  refine ⟨integrable_finsetSum _ hi,?_⟩
  unfold sheet
  rw [integral_finsetSum _ hi,mul_sum]
  exact sum_congr rfl fun j _ => (atom_test e hw (W j) j).2

def avg (w : ℝ) (W : Site L → Site L → ℝ) := (∑ j, ∑ p, W j p)/(w^3*𝑽^2)

theorem double_sum (h : Scale x L α B w) (hW : ∀ j p, W j p ≠ 0 → Far α B w p) :
    avg w W = (∑ e : Arc, ∫ u, sheet e w W u ∂fullMeasure)/(2*π)^2 := by
  simp_rw [(sheet_test _ h.width W).2]
  rw [←mul_sum,sum_comm]
  simp_rw [←coarea h.mesh (hW _)]
  rw [←sum_div,weight,avg]
  field_simp

end Offset
end Moat
