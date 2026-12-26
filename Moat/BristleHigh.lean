module

public import Moat.BristleFloor

/-! # A radial majorant also beyond the angular sector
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

def margin (C : ℝ) := 2*10^56+73728*C^5

variable (h : Frame x L a w)
include h

omit [NeZero L] in
theorem cheap : budget a ≤ 1/a := by
  unfold budget
  linarith only [log_le_sub_one_of_pos (one_div_pos.mpr h.ap)]

theorem high_exchange (ha : a ≤ axis p) (hp : w ≤ height p) :
    |𝓔 𝓩 p| ≤ 10^56/a^3*faded w p := by
  have hr := h.ap.trans_le ha
  have hw := h.width
  have hb := zero_lt_one.trans_le h.budget
  have hl := h.ap
  rcases le_total (height p) (axis p^2) with he|he
  · refine (exchanged h ⟨ha,he⟩).trans
      (mul_le_mul_of_nonneg_right ?_ (fade_pos hw p).le)
    refine (mul_le_mul (div_le_div_of_nonneg_left (by positivity : (0:ℝ)≤10^56) hl ha)
      (cheap h) hb.le (by positivity)).trans ?_
    field_simp
    linarith only [h.small]
  refine (tall h ((pow_le_pow_left₀ hl.le ha 2).trans he) hp).trans
    (mul_le_mul_of_nonneg_right ?_ (fade_pos hw p).le)
  field_simp
  linarith only [h.small]

theorem high_row (hd : Tame C d) (hc : C ≤ 1/x) (ha : a ≤ axis p)
    (hn : ¬closeToTip x w (p-𝑺)) (hb : ¬band x a w p) :
    |𝓗 p| ≤ margin C/a^3*faded w p := by
  have hp : 1/x*w < height p := lt_of_not_ge fun hh => hb ⟨ha,hh⟩
  have hw := h.width
  have hC := hd.one
  have hl := h.ap
  have h₁ := high_exchange h ha (h.thick.trans hp.le)
  have h₂ : |turn a w d p| ≤ 36864*C^5/a^3*faded w p := by
    refine (turned h hd hc p).trans (mul_le_mul ?_ ?_ (Track.weight_pos ..) (by positivity))
    · exact le_div_self (by positivity) (pow_pos hl _)
        (pow_le_one₀ hl.le (by linarith only [h.small]))
    change faded w p^2 ≤ faded w p
    nlinarith only [fade_le hw p,fade_pos hw p]
  rw [remote h hd hc hn hb]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ)≤2))
    (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ)≤2))).trans_eq (by rw [margin];ring)

end Bristle
end Moat
