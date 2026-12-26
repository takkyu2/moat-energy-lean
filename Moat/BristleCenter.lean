module

public import Moat.BristlePair
public import Moat.BristleRemainder

/-! # A uniform radial majorant for the true diagonal difference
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

def fee (b : ℝ) := 64*(2*residualC+85+|b|)

theorem fee_pos (b : ℝ) : 0 < fee b := by
  have := residualC_pos
  unfold fee;positivity

theorem diagonal (h : Frame x L a w) (hp : a ≤ axis p)
    (ht : |(t/w)^2/2-log (1/w)| ≤ 1) :
    |center a w t b p| ≤ fee b * major a w p := by
  have hr := h.ap.trans_le hp
  have hb := zero_lt_one.trans_le h.budget
  by_cases hs : 𝓕 p
  · have hc : axis p ≤ cost (momentum p) := J_le_cost (momentum p)
    have hu : 1 ≤ budget a/axis p := (one_le_div hr).mpr ((axis_le _).trans h.budget)
    have he : |4*((t/w)^2/2-log (1/w))/cost (momentum p)| ≤ 4*(budget a/axis p) := by
      rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),
        abs_of_pos (hr.trans_le hc),←mul_div_assoc]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (ht.trans h.budget)
        (by norm_num)) hr hc
    have h₁ : |Gauge.remainder w p + b - 4*((t/w)^2/2-log (1/w))/cost (momentum p)| ≤
        (2*residualC+85+|b|)*(budget a/axis p) := by
      refine (abs_sub ..).trans ((add_le_add (abs_add_le ..) he).trans ?_)
      refine (add_le_add (add_le_add (regular_row h hs)
        (le_mul_of_one_le_right (abs_nonneg b) hu)) le_rfl).trans_eq ?_
      ring
    have h₂ : |𝓩 p| ≤ 64*faded w p := by
      refine (zed_radial h.ap h.width p).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      change faded w p^2 ≤ faded w p
      nlinarith only [fade_pos h.width p,fade_le h.width p]
    rw [cancellation h.ap hs,abs_mul]
    exact (mul_le_mul h₂ h₁ (abs_nonneg _) ((abs_nonneg _).trans h₂)).trans_eq
      (by rw [major,fee];ring)
  rw [center_zero hs,abs_zero]
  exact mul_nonneg (fee_pos b).le (major_pos h hp).le

end Bristle
end Moat
