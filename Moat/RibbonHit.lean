module

public import Moat.RibbonPoint

/-! # Cells retained by a power separated angular and radial cutoff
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

structure Hit (x : ℝ) (L : ℕ) [NeZero L] (α B w : ℝ) (e : Arc) (u : ℝ × ℝ)
    (K : Site L) : Prop extends Scale x L α B w where
  base : u.1 ∈ Set.Ioo (0:ℝ) 1
  valid : u ∈ live e w
  cell : point e w u ∈ Tiles.tile K
  support : Far α B w K

variable (h : Hit x L α B w e u K)
include h

theorem Hit.index : |radialIndex w K - u.2| ≤ x^36 :=
  index_estimate h.toScale h.cell (point_level h.width h.valid)

theorem Hit.index_range : |radialIndex w K| ≤ B := radial_mem h.width h.support

theorem Hit.strip : |u.2| ≤ 2*B := by
  linarith only [h.index_range,h.index,h.cap 36,h.outer,abs_sub_abs_le_abs_sub u.2 (radialIndex w K),
    abs_sub_comm u.2 (radialIndex w K)]

theorem Hit.near : ‖point e w u - arc e u.1‖ ≤ x^396 := by
  refine point_near h.toSmall h.base h.valid ?_
  rw [abs_mul,abs_of_pos h.width,mul_comm]
  refine (mul_le_mul_of_nonneg_right h.strip h.width.le).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left h.extent (by norm_num : (0:ℝ) ≤ 2)).trans h.drop

theorem Hit.sine : |J (arc e u.1)-jac false K| ≤ x^36 :=
  contour_diff (i:=K.1) (j:=K.2) (e:=e) h.mesh h.support h.base h.cell.1

theorem Hit.lower : x ≤ J (arc e u.1) := by
  have hh : x^36 ≤ x := by simpa using h.mono (i:=1) (j:=36)
  linarith only [h.pos,h.inner,hh,(abs_le.mp h.sine).1,h.support.1 false]

theorem Hit.params : Params x (land K) (arc e u.1) := by
  refine ⟨h.toSmall,arc_mem e (Set.Ioo_subset_Icc_self h.base),h.lower,?_⟩
  rw [norm_sub_rev]
  have hh := dist_triangle (land K) (point e w u) (arc e u.1)
  simp only [dist_eq_norm] at hh
  refine hh.trans ?_
  have ht := land_close h.cell
  linarith only [ht,h.fine,h.near,h.mono (i:=396) (j:=840),h.drop (i:=320) (j:=396) (C:=3)]

theorem Hit.ratio : |J (arc e u.1) / J (point e w u) - 1| ≤ x^390 := by
  have he : |J (arc e u.1) - J (point e w u)| ≤ x^396 := by
    rw [abs_sub_comm]
    exact (abs_abs_sub_abs_le _ _).trans ((abs_sin_sub_sin_le _ _).trans
      ((dy_le (point e w u - arc e u.1)).trans h.near))
  have hx := h.pos
  have hp : x^2 ≤ J (point e w u) := by
    have h1 : 2*x^2 ≤ x := by simpa using h.drop (i:=1) (j:=2) (C:=2)
    linarith only [hx,h.lower,h.mono (i:=2) (j:=396),h1,(abs_le.mp he).2]
  have hj := (pow_pos hx 2).trans_le hp
  rw [div_sub_one hj.ne',abs_div,abs_of_pos hj,div_le_iff₀ hj]
  refine he.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hp (pow_nonneg hx.le _)))
  rw [←pow_add]
  exact h.mono

theorem Hit.value (f : Site L → ℝ) :
    grid e w f u =
    Contour.density u.1 * (J (arc e u.1)/J (point e w u)) * f K := by
  rw [grid,sample_eq,ite_eq_left h.valid,paint_value f h.cell]

end Ribbon
end Moat
