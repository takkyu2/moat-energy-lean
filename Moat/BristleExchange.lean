module

public import Moat.BristleCore
public import Moat.BristleDecay

/-! # Radial decay for an exchanged row with the trimer mass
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

omit [NeZero L] in
theorem kinetic (w : ℝ) (q : Site L) :
    height q^2 ≤ TripleSquare.dispersion (Tiles.mass w) q := by
  rw [show height q = |Duet.band q| from rfl,sq_abs,TripleSquare.dispersion]
  exact le_add_of_nonneg_right (Plume.positive _ _)

omit [NeZero L] in
theorem kinetic_pos (w : ℝ) (q : Site L) :
    0 ≤ TripleSquare.dispersion (Tiles.mass w) q := (sq_nonneg _).trans (kinetic w q)

omit [NeZero L] in
theorem legs_pos (w : ℝ) (q p : Site L) :
    0 ≤ TripleSquare.legs 𝑺 (TripleSquare.dispersion (Tiles.mass w)) q p :=
  add_nonneg (add_nonneg (kinetic_pos ..) (kinetic_pos ..)) (kinetic_pos ..)

theorem exchanged (h : Frame x L a w) (hp : Sector a p) :
    |𝓔 𝓩 p| ≤ 10^56/axis p * budget a * faded w p := by
  have hv := volume_pos L
  have hw := h.width
  have hb := zero_lt_one.trans_le h.budget
  have hr := h.ap.trans_le hp.1
  have he (q : Site L) : |𝓩 q/𝓖 q p| ≤ 64*(Track.weight w q / distance a w p q^2) := by
    have hu := (h.fp p).trans_le (lower a w p q)
    rw [abs_div,abs_of_nonneg (legs_pos w q p),←mul_div_assoc]
    exact div_le_div₀ (mul_nonneg (by norm_num) (Track.weight_pos ..)) (zed_radial h.ap hw q)
      (pow_pos hu 2) (h.distance_le hp.1 q)
  rw [TripleSquare.exchange,abs_div,abs_of_pos hv,div_le_iff₀ hv]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun q _ => he q)).trans ?_)
  rw [←mul_sum]
  refine (mul_le_mul_of_nonneg_left (h.regular hp) (by norm_num : (0:ℝ) ≤ 64)).trans ?_
  have hu := fade_pos hw p
  field_simp
  norm_num

end Bristle
end Moat
