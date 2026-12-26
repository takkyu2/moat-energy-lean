module

public import Moat.BristleFrame

/-! # Two exchanged terms and the tagged endpoint in an outer row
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

def branch (a w : ℝ) (d : Momentum → ℝ) (p q : Site L) :=
  endpointAt w d q * Barb.gate (2*a) (1/a) w p (𝑺-q-p)

def turn (a w : ℝ) (d : Momentum → ℝ) (p : Site L) :=
  TripleSquare.exchange 𝑺 (TripleSquare.dispersion (Tiles.mass w)) (branch a w d p) p

omit [NeZero L] in
theorem branch_flip (a w : ℝ) (d : Momentum → ℝ) (p q : Site L) :
    branch a w d p (𝑺-q-p) = endpointAt w d (𝑺-q-p)*Barb.gate (2*a) (1/a) w q p := by
  rw [branch,show 𝑺-(𝑺-q-p)-p = q by abel,Barb.gate_comm]

theorem outer_row (he : 𝜺 p = 0) :
    Duet.marginal (Barb.kernel (2*a) (1/a) w d) p =
      w/𝑽 * (𝓩 p * 𝓡 p + 2*𝓔 𝓩 p + 2*turn a w d p) := by
  have hf (q : Site L) :
      Barb.kernel (2*a) (1/a) w d q p =
        w/𝑽^2 * (𝓩 q/𝓖 q p + 𝓩 p*(1/𝓖 q p) + 𝓩 (𝑺-q-p)/𝓖 q p +
          branch a w d p q/𝓖 q p + branch a w d p (𝑺-q-p)/𝓖 q p) := by
    rw [Barb.kernel,Barb.numerator,TripleSquare.legs,he,branch_flip,branch]
    ring
  simp only [Duet.marginal,hf,←mul_sum,sum_add_distrib]
  rw [TripleSquare.reverse,TripleSquare.reverse,turn,TripleSquare.resolvent,
    TripleSquare.exchange,TripleSquare.exchange]
  ring

end Bristle
end Moat
