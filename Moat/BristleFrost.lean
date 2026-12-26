module

public import Moat.BristleTail

/-! # A summable majorant for the part near the vertical axis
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
local notation "𝓢" => source (2*a) (1/a) w d
local notation "𝓤" => Barb.outside x (2*a) (1/a) w d
local notation "𝓗" => rest x a w t b d

def iceWeight (x a w : ℝ) (p : Site L) :=
  if p ∈ univ \ PairLog.disk (reach w) (w/x^7) then
    10^210*w^2/a^8 * ((1/reach w p)/reach w p^2) else 0

variable (h : Frame x L a w)
include h

theorem ice_pos (p : Site L) : 0 ≤ iceWeight x a w p := by
  have hr : 0 < reach w p := Loom.radius_pos h.width _
  unfold iceWeight;split <;> positivity

theorem ice_sum :
    ∑ p : Site L, iceWeight x a w p ≤ 10^215*(x^7/a^8)*w*𝑽 := by
  have hx := h.pos
  have ha := h.ap
  have hw := h.width
  have hv := volume_pos L
  have ht : w ≤ w/x^7 := (le_div_iff₀ (by positivity)).mpr
    (mul_le_of_le_one_right hw.le (h.cap 7))
  unfold iceWeight
  rw [←sum_filter,filter_mem_eq_inter,univ_inter,←mul_sum]
  refine (mul_le_mul_of_nonneg_left (reach_tail h ht)
    (by positivity : 0 ≤ 10^210*w^2/a^8)).trans ?_
  field_simp
  norm_num

end Bristle
end Moat
