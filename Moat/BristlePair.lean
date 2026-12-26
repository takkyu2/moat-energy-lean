module

public import Moat.BristleBill

/-! # Algebraic cancellation of the leading diagonal against the prescribed pair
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

def center (a w t b : ℝ) (p : Site L) :=
  Gauge.zed (2*a) (1/a) w p *
    (TripleSquare.resolvent 𝑺 (TripleSquare.dispersion (Tiles.mass w)) p + b) -
    2*(t/w)^2 * Gauge.pick (2*a) (1/a) w Gauge.principal p

omit [NeZero L] in
theorem principal (ha : 0 < a) (hp : 𝓕 p) :
    𝓟 p = 𝓩 p/cost (momentum p) := by
  have hj : 2*a ≤ J (momentum p) := hp.1 false
  rw [Gauge.pick_value hp,Gauge.principal,Gauge.zed,Gauge.pick_value hp,Z,radial]
  have hz : 0 < cost (momentum p) := (by positivity : 0 < 2*a).trans_le
    (hj.trans (J_le_cost _))
  field_simp

theorem cancellation (ha : 0 < a) (hp : 𝓕 p) :
    center a w t b p =
      𝓩 p * (Gauge.remainder w p + b -
        4*((t/w)^2/2-log (1/w))/cost (momentum p)) := by
  rw [center,principal ha hp,Gauge.remainder,Gauge.mainTerm,Gauge.row]
  ring

theorem center_zero (hp : ¬𝓕 p) : center a w t b p = 0 := by
  rw [center,zed_zero hp,Gauge.pick,Gauge.trim,ite_eq_right hp];ring

end Bristle
end Moat
