module

public import Moat.BristleAngle

/-! # Integrating the cubic tail away from the carrier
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

variable (h : Frame x L a w)
include h

theorem reach_count (ht : w ≤ t) :
    ((PairLog.disk (reach (L:=L) w) t).card:ℝ) ≤ 2304*𝑽*t^2 := by
  have hw := h.width
  have hu := hw.trans_le ht
  have hv : 1 ≤ 4*t*L :=
    (enough h.toScale).trans (mul_le_mul_of_nonneg_right (by linarith only [ht,hw]) (by positivity))
  have he : ((PairLog.disk (reach (L:=L) w) t).card:ℝ) ≤
      ((Track.ball (0:Site L) (4*t)).card:ℝ) := by
    refine Nat.cast_le.mpr (card_le_card_of_injOn (fun p => p-𝑺) ?_ ?_)
    · intro p hp
      refine mem_filter.mpr ⟨mem_univ _,(gap_land (p-𝑺)).trans ?_⟩
      have hh : w + ‖land (p-𝑺)‖ ≤ t := (mem_filter.mp hp).2
      linarith only [hh,hw]
    exact (Equiv.subRight 𝑺).injective.injOn
  exact (he.trans (Track.ball_count _ (by positivity) hv)).trans_eq (by ring)

theorem reach_sum (ht : w ≤ t) :
    ∑ p ∈ PairLog.disk (reach (L:=L) w) t, 1/reach w p ≤ 4*(2304*𝑽)*t := by
  have hw := h.width
  have hv := volume_pos L
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (t/w) (by norm_num : (1:ℝ)<2)
  exact PairLog.inside hw (by positivity) (fun p => Loom.radius_min _ (p-𝑺))
    (fun _ hu => reach_count h hu) ht ((div_lt_iff₀ hw).mp hn).le

theorem reach_tail (ht : w ≤ t) :
    ∑ p ∈ univ \ PairLog.disk (reach (L:=L) w) t, (1/reach w p)/reach w p^2 ≤
      36864*𝑽/t := by
  have hu := h.width.trans_le ht
  have hv := volume_pos L
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (5/t) (by norm_num : (1:ℝ)<2)
  have he := PairLog.decay_steps (h:=reach (L:=L) w)
    (fun p => (one_div_pos.mpr (Loom.radius_pos h.width (p-𝑺))).le)
    hu (show 0 ≤ 4*(2304*𝑽) by positivity)
    (fun _ hj => reach_sum h (ht.trans hj)) ((div_lt_iff₀ hu).mp hn).le
  have hi : (fun a b : Site L => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Site L)) := Subsingleton.elim _ _
  rw [hi,show PairLog.disk (reach (L:=L) w) 5 = univ from
    filter_true_of_mem (fun p _ => short h p)] at he
  exact he.trans_eq (by ring)

theorem remote_reach (hp : ¬closeToTip x w (p-𝑺)) : w/x^7 < reach w p := by
  have hw := h.width
  have hx := h.pos
  rw [reach,Loom.radius_scaled hw,div_eq_mul_one_div]
  exact mul_lt_mul_of_pos_left (lt_add_of_pos_of_lt zero_lt_one (not_le.mp hp)) hw

end Bristle
end Moat
