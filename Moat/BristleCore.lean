module

public import Moat.BristleDisk

/-! # A logarithmic core and a summable tail at each regular angle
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


variable (h : Frame x L a w)
include h

theorem Frame.inner_sum (hp : Sector a p) :
    ∑ q ∈ PairLog.disk (distance a w p) (heightMax a w p),
      Track.weight w q / distance a w p q^2 ≤
        (10^51*𝑽/axis p*w)/heightMax a w p * Bristle.budget a := by
  have hv := volume_pos L
  have hw := h.width
  have ha := h.ap
  have hr := ha.trans_le hp.1
  have hd := h.fp p
  rcases le_total (floor a w p) w with hl|hl
  · rw [heightMax,max_eq_right hl,mul_div_cancel_right₀ _ hw.ne']
    have hu : w/floor a w p ≤ 1/a := by
      rw [div_le_div_iff₀ hd ha,one_mul,mul_comm];exact le_max_left ..
    have he := PairLog.initial (f:=fun _ : Site L => (1:ℝ)) (fun _ => zero_le_one)
      hd (by positivity : 0 ≤ 10^50*𝑽/axis p) (Bristle.lower a w p)
      (fun t ht => by simpa using h.card hp ht) hl
    refine (sum_le_sum fun q _ => div_le_div_of_nonneg_right
      (Track.weight_le hw q) (sq_nonneg _)).trans (he.trans ?_)
    have h₁ := mul_le_mul_of_nonneg_left (show 1 + log (w/floor a w p) ≤ Bristle.budget a from
      add_le_add le_rfl (log_le_log (by positivity) hu)) (div_nonneg hv.le hr.le)
    have h₂ := mul_le_mul_of_nonneg_left h.budget (div_nonneg hv.le hr.le)
    rw [mul_div_assoc,mul_div_assoc]
    linarith only [h₁,h₂,div_pos hv hr]
  rw [heightMax,max_eq_left hl]
  refine (sum_le_sum (fun q _ => div_le_div_of_nonneg_left (Track.weight_pos w q)
    (pow_pos hd 2) (pow_le_pow_left₀ hd.le (Bristle.lower a w p q) 2))).trans ?_
  rw [←sum_div]
  refine (div_le_div_of_nonneg_right (h.count hp le_rfl) (sq_nonneg _)).trans ?_
  refine le_trans (le_of_eq ?_) (le_mul_of_one_le_right (by positivity) h.budget)
  field_simp

def faded (w : ℝ) (p : Site L) := w/(w+height p)

omit h [NeZero L] in
theorem fade_pos (hw : 0 < w) (p : Site L) : 0 < faded w p :=
  div_pos hw (add_pos_of_pos_of_nonneg hw (height_nonneg _))

omit h [NeZero L] in
theorem fade_le (hw : 0 < w) (p : Site L) : faded w p ≤ 1 :=
  (div_le_one (add_pos_of_pos_of_nonneg hw (height_nonneg _))).mpr
    (le_add_of_nonneg_right (height_nonneg _))

theorem Frame.regular (hp : Sector a p) :
    ∑ q, Track.weight w q / distance a w p q^2 ≤
      10^53*𝑽/axis p * Bristle.budget a * faded w p := by
  have hv := volume_pos L
  have hw := h.width
  have hr := h.ap.trans_le hp.1
  have hb := zero_lt_one.trans_le h.budget
  have ht : 0 < heightMax a w p := hw.trans_le (le_max_right ..)
  have hu := height_nonneg p
  rw [←sum_sdiff (subset_univ (PairLog.disk (distance a w p) (heightMax a w p)))]
  refine (add_le_add (h.outer_sum hp) (h.inner_sum hp)).trans ?_
  have hh : w + height p ≤ 2*heightMax a w p := by
    have h₁ : w ≤ heightMax a w p := le_max_right ..
    have h₂ : height p ≤ heightMax a w p := (le_max_right ..).trans (le_max_left ..)
    linarith only [h₁,h₂]
  rw [faded]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hh hb.le,
    mul_le_mul_of_nonneg_right h.budget ht.le, ht,hh]

end Bristle
end Moat
