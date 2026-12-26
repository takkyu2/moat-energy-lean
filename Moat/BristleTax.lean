module

public import Moat.BristleFrame

/-! # A logarithmic angular integral with the actual radial weight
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

def toll (x a w : ℝ) (p : Site L) := if band x a w p then Track.weight w p else 0
def root (a : ℝ) (p : Site L) := √(max a (axis p))

omit [NeZero L] in
theorem toll_pos (x a w : ℝ) (p : Site L) : 0 ≤ toll x a w p := by
  rw [toll];split
  · exact Track.weight_pos ..
  exact le_rfl

variable (h : Frame x L a w)
include h

theorem angular (ht : √a ≤ t) :
    ∑ p ∈ PairLog.disk (root (L:=L) a) t, toll x a w p ≤ 48000000*w*𝑽*t^2 := by
  have ha := h.ap
  have hl := (Real.sqrt_le_iff.mp ht).2
  have hs := h.wide (δ:=2*t^2) (by linarith only [h.lower,hl,ha])
  have he (p) (hp : p ∈ PairLog.disk (root (L:=L) a) t) :
      toll x a w p ≤ fringe (2*t^2) w p := by
    rw [toll]
    split
    · rename_i hh
      have hu := (sqrt_le_iff.mp (mem_filter.mp hp).2).2
      apply fringe_le (o:=false) h.box hs hh.2
      change axis p < _
      linarith only [(le_max_right a (axis p)).trans hu,ha,hl]
    exact fringe_pos ..
  refine (sum_le_sum he).trans ?_
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => fringe_pos ..)).trans
    ((fringe_sum hs).trans_eq (by ring))

theorem tax :
    ∑ p ∈ selected x a w L, Track.weight w p / axis p ≤ 500000000*w*𝑽*budget a := by
  have ha := h.ap
  have hw := h.width
  have hv := volume_pos L
  have he : a ≤ 1 := by linarith only [h.small]
  have ht : √a ≤ 1 := sqrt_le_one.mpr he
  have hl : log (1/√a) ≤ log (1/a) := by
    apply log_le_log (by positivity)
    exact one_div_le_one_div_of_le ha (le_sqrt_of_sq_le (by nlinarith))
  have hm := PairLog.initial (h:=root (L:=L) a) (toll_pos x a w) (sqrt_pos.mpr ha)
    (by positivity : 0 ≤ 48000000*w*𝑽)
    (fun p => sqrt_le_sqrt (le_max_left ..)) (fun _ hh => angular h hh) ht
  have hu : PairLog.disk (root (L:=L) a) 1 = univ :=
    filter_true_of_mem fun p _ => sqrt_le_one.mpr (max_le he (axis_le _))
  rw [hu] at hm
  refine le_trans (le_of_eq ?_) (hm.trans ?_)
  · rw [selected,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : band x a w p
    · rw [toll,ite_eq_left hp,ite_eq_left hp,root,max_eq_right hp.1,sq_sqrt (axis_nonneg _)]
    rw [toll,ite_eq_right hp,ite_eq_right hp,zero_div]
  have h₁ := mul_le_mul_of_nonneg_left (show 1 + log (1/√a) ≤ budget a from
    add_le_add le_rfl hl) (mul_nonneg hw.le hv.le)
  have h₂ := mul_le_mul_of_nonneg_left h.budget (mul_nonneg hw.le hv.le)
  linarith only [h₁,h₂,mul_pos hw hv]

end Bristle
end Moat
