module

public import Moat.BristleLog
public import Moat.BristleHit

/-! # A pointwise logarithmic bound after subtracting the exact leading term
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

local notation "𝜺" => endpointAt w d
local notation "𝓡" => TripleSquare.resolvent 𝑺 𝑫
local notation "𝓔" => TripleSquare.exchange 𝑺 𝑫
local notation "𝓟" => Gauge.pick (2*a) (1/a) w Gauge.principal
local notation "𝓕" => Far (2*a) (1/a) w
variable {C : ℝ}

theorem regular_row (h : Frame x L a w) (hp : 𝓕 p) :
    |Gauge.remainder w p| ≤ (2*residualC+81)*budget a/axis p := by
  obtain ⟨e,u,hu⟩ := meet h hp
  have hs : |J (arc e u.1)-axis p| ≤ x^36 := hu.sine
  have hj : 2*a ≤ axis p := hp.1 false
  have hh : x^36 ≤ a := (by simpa using h.mono (i:=1) (j:=36) : x^36 ≤ x).trans h.ax
  have hl : a ≤ J (arc e u.1) := by linarith only [hj,hh,(abs_le.mp hs).1]
  have hv : axis p ≤ 2 * J (arc e u.1) := by linarith only [hl,hh,(abs_le.mp hs).1]
  have hr := h.ap.trans_le (h.selected hp).1
  have hb := zero_lt_one.trans_le h.budget
  have hc := residualC_pos
  have hd := regular_finite h.ap h.small hu.params.mem hl hu.strip
  have hf : |Gauge.finite (arc e u.1) u.2| ≤ 2*(residualC+40)*budget a/axis p := by
    refine hd.trans ?_
    rw [div_le_div_iff₀ (h.ap.trans_le hl) hr]
    exact (mul_le_mul_of_nonneg_left hv
      (by positivity : 0 ≤ (residualC+40)*budget a)).trans_eq (by ring)
  have ht : x^16 ≤ budget a/axis p := (h.cap 16).trans
    ((one_le_div hr).mpr ((axis_le p).trans h.budget))
  have he := abs_sub_abs_le_abs_sub (Gauge.remainder w p) (Gauge.finite (arc e u.1) u.2)
  refine le_trans (show |Gauge.remainder w p| ≤ budget a/axis p +
      2*(residualC+40)*budget a/axis p by
        linarith only [he,hf,ht,Gauge.remainder_diff h.box hu]) (le_of_eq (by ring))

end Bristle
end Moat
