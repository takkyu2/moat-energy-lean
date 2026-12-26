module

public import Moat.BristleFrame

/-! # A radial majorant for the lattice source
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bristle
open Contour Chords Fiber Ribbon Offset Tiles
open Shear hiding Arc
open LZ
variable {L : ℕ} [NeZero L] {i j p q k l : Site L}
    {x a w s t r δ b u m A β V : ℝ} {d : Momentum → ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
local notation "𝑫" => TripleSquare.dispersion (Tiles.mass w)
local notation "𝓖" => TripleSquare.legs 𝑺 𝑫
local notation "𝓩" => Gauge.zed (2*a) (1/a) w
set_option exponentiation.threshold 5000


omit [NeZero L] in
theorem z_bound {q : Momentum} (hc : 0 < cost q) (t : ℝ) :
    |Z q t| ≤ 64*(1/(1+|t|)^2) := by
  rw [Z,abs_of_pos (radial_pos hc _),radial,←mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := sq_nonneg (1-|t|)
  rw [sub_sq,sq_abs] at hh
  rw [add_sq,sq_abs]
  linarith only [mul_le_mul_of_nonneg_left (show 1^2+2*1*|t|+t^2 ≤ 2+2*t^2 by linarith)
    hc.le,mul_le_mul_of_nonneg_right (cost_le q) (sq_nonneg t),hc,sq_nonneg t]

omit [NeZero L] in
theorem zed_radial (ha : 0 < a) (hw : 0 < w) (p : Site L) :
    |𝓩 p| ≤ 64*Track.weight w p := by
  by_cases hp : Far (2*a) (1/a) w p
  · rw [zed_value hp,Offset.value,weight_form hw]
    exact z_bound ((show 0 < 2*a by positivity).trans_le
      ((hp.1 false).trans (J_le_cost (momentum p)))) _
  rw [zed_zero hp,abs_zero]
  exact mul_nonneg (by norm_num) (Track.weight_pos ..)

end Bristle
end Moat
