module

public import Moat.BristleHigh
public import Moat.BristleCool

/-! # A common scalar cost for the radial tail and the tip region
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

def warm (x a w C : ℝ) (p : Site L) :=
  5*(margin C/a^3)^2 * (4/(1/x)^2) * Track.weight (1/x*w) p

variable (h : Frame x L a w)
include h

omit h [NeZero L] in
theorem warm_pos (x a w C : ℝ) (p : Site L) : 0 ≤ warm x a w C p :=
  mul_nonneg (by positivity) (Track.weight_pos ..)

theorem warm_sum (C : ℝ) :
    ∑ p : Site L, warm x a w C p ≤ 640000*margin C^2*(x/a^6)*w*𝑽 := by
  have hx := h.pos
  have hw := h.width
  have ha := h.ap
  rw [show (∑ p : Site L, warm x a w C p) =
      5*(margin C/a^3)^2*(4/(1/x)^2) * (∑ p : Site L, Track.weight (1/x*w) p) by
        simp only [warm,mul_sum]]
  exact (mul_le_mul_of_nonneg_left
    (all_weight (mul_pos (h.wide h.lower).range hw) (enough_band (h.wide h.lower)))
    (by positivity : 0 ≤ 5*(margin C/a^3)^2*(4/(1/x)^2))).trans_eq (by field_simp;ring)

theorem warm_trace (hd : Tame C d) (hc : C ≤ 1/x) (ha : a ≤ axis p)
    (hn : ¬closeToTip x w (p-𝑺)) (hb : ¬band x a w p) :
    trace x a w t b d p^2 * reach w p ≤ warm x a w C p := by
  have hp : 1/x*w < height p := lt_of_not_ge fun hh => hb ⟨ha,hh⟩
  have he := high_row (b:=b) (t:=t) h hd hc ha hn hb
  rw [trace,ite_eq_right hb,←sq_abs]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) he 2)
    (Loom.radius_pos h.width _).le).trans ?_
  refine (mul_le_mul_of_nonneg_left (short h p) (sq_nonneg _)).trans ?_
  rw [mul_pow,mul_comm _ 5,←mul_assoc]
  refine (mul_le_mul_of_nonneg_left (outer_weight h.width (one_div_pos.mpr h.pos) hp.le)
    (by positivity : 0 ≤ 5*(margin C/a^3)^2)).trans_eq ?_
  rw [warm,mul_assoc (5*_)]

end Bristle
end Moat
