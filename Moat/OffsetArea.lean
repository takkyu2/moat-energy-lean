module

public import Moat.GaugeLeading

/-! # The scaled two-dimensional cell for the momentum offset at a carrier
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

def plane (w : ℝ) (j : Site L) := {D : Momentum | w • D ∈ Tiles.tile j}
def location (w : ℝ) (j : Site L) : Momentum := w⁻¹ • land j

omit [NeZero L] in
theorem plane_meas (w : ℝ) (j : Site L) : MeasurableSet (plane w j) :=
  (show Continuous (fun v : Momentum => w • v) by fun_prop).measurable (tile_measurable j)

theorem unique (hi : D ∈ plane w i) (hj : D ∈ plane w j) : i = j :=
  Tiles.tile_unique hi hj

omit [NeZero L] in
theorem scaled_cell (hw : 0 < w) (i : ZMod L) :
    {x : ℝ | w*x ∈ cell i} = Set.Ico (node i/w) ((node i + Atlas.step L)/w) := by
  ext y
  simp only [cell,Set.mem_ofPred_eq,Set.mem_Ico,div_le_iff₀ hw,lt_div_iff₀ hw,mul_comm w y]

theorem length (hw : 0 < w) (i : ZMod L) :
    MeasureTheory.volume.real {x : ℝ | w*x ∈ cell i} = Atlas.step L / w := by
  rw [scaled_cell hw,Real.volume_real_Ico,←sub_div,add_sub_cancel_left,
    max_eq_left (div_nonneg (step_pos _).le hw.le)]

def weight (L : ℕ) (w : ℝ) := (2*π)^2/(w^2*Moat.volume L)

theorem area (hw : 0 < w) (j : Site L) :
    MeasureTheory.volume.real (plane w j) = weight L w := by
  have he : plane w j = {x : ℝ | w*x ∈ cell j.1} ×ˢ {y : ℝ | w*y ∈ cell j.2} := by
    ext D
    rfl
  rw [he,measureReal_def,Measure.volume_eq_prod,Measure.prod_prod,ENNReal.toReal_mul,
    ←measureReal_def,←measureReal_def,length hw,length hw,weight,Atlas.step,Moat.volume]
  ring

theorem plane_finite (hw : 0 < w) (j : Site L) :
    MeasureTheory.volume (plane w j) ≠ ⊤ := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  have hh : 0 < MeasureTheory.volume.real (plane w j) := by
    rw [area hw,weight,Moat.volume]
    positivity
  exact (ENNReal.toReal_pos_iff.mp hh).2.ne

theorem close (h : Scale x L α B w) (hj : D ∈ plane w j) :
    ‖location w j - D‖ ≤ x^36 := by
  have hw := h.width
  change w • D ∈ Tiles.tile j at hj
  rw [location,show w⁻¹ • land j - D = w⁻¹ • (land j - w • D) by
    rw [smul_sub,inv_smul_smul₀ hw.ne'],norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hw),
    inv_mul_le_iff₀ hw]
  rw [mul_comm]
  exact (land_close hj).trans (by linarith only [h.narrow,step_pos L])

theorem cover (L : ℕ) [NeZero L] (hw : 0 < w) (hd : w * ‖D‖ ≤ 1) :
    ∃ j : Site L, D ∈ plane w j := by
  have h₁ (x : ℝ) (hx : |x| ≤ ‖D‖) : w*x ∈ Set.Ico (-π) π := by
    have hh : |w*x| ≤ 1 := by
      rw [abs_mul,abs_of_pos hw]
      exact (mul_le_mul_of_nonneg_left hx hw.le).trans hd
    constructor <;> linarith only [abs_le.mp hh,pi_gt_three]
  obtain ⟨i,hi⟩ := Atlas.cover L (h₁ _ (dx_le D))
  obtain ⟨k,hk⟩ := Atlas.cover L (h₁ _ (dy_le D))
  exact ⟨(i,k),hi,hk⟩

end Offset
end Moat
