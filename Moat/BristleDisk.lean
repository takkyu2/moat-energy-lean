module

public import Moat.BristleIndex

/-! # Exchange bounds across the whole regular angular sector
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


def Sector (a : ℝ) (p : Site L) := a ≤ axis p ∧ height p ≤ (axis p)^2

variable (h : Frame x L a w)
include h

omit [NeZero L] in
theorem Frame.sector (hp : band x a w p) : Sector a p := ⟨hp.1,hp.2.trans (h.depth hp)⟩

omit [NeZero L] in
theorem Frame.cut (hp : Sector a p) : floor a w p ≤ (axis p)^2 := by
  have hh : w ≤ a := h.thick.trans ((h.wide h.lower).extent.trans
    ((by simpa using h.mono (i:=1) (j:=799) : x^799 ≤ x).trans h.ax))
  exact max_le ((mul_le_mul hp.1 (hh.trans hp.1) h.width.le
    (axis_nonneg _)).trans_eq (sq _).symm) hp.2

theorem Frame.card (hp : Sector a p) (ht : floor a w p ≤ t) :
    ((PairLog.disk (distance a w p) t).card:ℝ) ≤ 10^50*𝑽/axis p*t^2 := by
  have hr := h.ap.trans_le hp.1
  exact PairLog.disk_count (k:=𝑺) (l:=-p) hr (h.fp p) (h.fine_floor p)
    (h.cut hp) ((Offset.tip_height h.box).le.trans (h.fp p).le)
    ((height_neg p).le.trans (le_max_right ..))
    (show jac false 𝑺 ≤ axis p/4 by rw [tip_jac h.box];positivity)
    (negative p) t ht

theorem Frame.count (hp : Sector a p) (ht : floor a w p ≤ t) :
    ∑ q ∈ PairLog.disk (distance a w p) t, Track.weight w q ≤ 10^51*𝑽/axis p*w*t := by
  have hr := h.ap.trans_le hp.1
  exact PairLog.weighted_count (k:=𝑺) (l:=-p) hr (h.fp p) (h.fine_floor p)
    (h.cut hp) ((Offset.tip_height h.box).le.trans (h.fp p).le)
    ((height_neg p).le.trans (le_max_right ..))
    (show jac false 𝑺 ≤ axis p/4 by rw [tip_jac h.box];positivity)
    (negative p) h.width (enough h.toScale) t ht

theorem Frame.outer_sum (hp : Sector a p) :
    ∑ q ∈ univ \ PairLog.disk (distance a w p) (heightMax a w p),
      Track.weight w q / distance a w p q^2 ≤ 4*(10^51*𝑽/axis p*w)/heightMax a w p := by
  have hr := h.ap.trans_le hp.1
  have hv := volume_pos L
  have hw := h.width
  have ht : 0 < heightMax a w p := hw.trans_le (le_max_right ..)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (3/heightMax a w p) (by norm_num : (1:ℝ)<2)
  have hh := PairLog.decay_steps (h:=distance a w p) (Track.weight_pos w) ht
    (show 0 ≤ 10^51*𝑽/axis p*w by positivity)
    (fun _ hu => h.count hp ((le_max_left ..).trans hu)) ((div_lt_iff₀ ht).mp hn).le
  unfold distance at *
  have hu : floor a w p ≤ 3 := (h.cut hp).trans
    ((pow_le_one₀ (axis_nonneg _) (axis_le _)).trans (by norm_num))
  rw [PairLog.disk_full hu] at hh
  have hi : (fun a b : Site L => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Site L)) := Subsingleton.elim _ _
  rw [hi] at hh
  exact hh

end Bristle
end Moat
