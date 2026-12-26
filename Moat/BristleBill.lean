module

public import Moat.BristleExchange
public import Moat.BristleTax
public import Moat.BristleTurn

/-! # A weighted square cost with only three logarithms of the angular cutoff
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

def major (a w : ℝ) (p : Site L) := budget a / axis p * faded w p

omit [NeZero L] in
theorem major_pos (h : Frame x L a w) (hp : a ≤ axis p) :
    0 < major a w p :=
  mul_pos (div_pos (zero_lt_one.trans_le h.budget) (h.ap.trans_le hp)) (fade_pos h.width _)

omit [NeZero L] in
theorem fade_major (h : Frame x L a w) (hp : a ≤ axis p) :
    faded w p ≤ major a w p :=
  le_mul_of_one_le_left (fade_pos h.width p).le
    ((one_le_div (h.ap.trans_le hp)).mpr ((axis_le _).trans h.budget))

theorem two_wings (h : Frame x L a w) (hd : Tame C d) (hc : C ≤ 1/x) (hp : Sector a p) :
    |2*𝓔 𝓩 p + 2*turn a w d p| ≤ (2*10^56 + 73728*C^5) * major a w p := by
  have hr := major_pos h hp.1
  have ht : Track.weight w p ≤ major a w p :=
    (show faded w p ^ 2 ≤ faded w p by
      nlinarith only [fade_pos h.width p,fade_le h.width p]).trans (fade_major h hp.1)
  have he : |𝓔 𝓩 p| ≤ 10^56 * major a w p := (exchanged h hp).trans_eq (by rw [major];ring)
  have hC := hd.one
  have hu := (turned h hd hc p).trans
    (mul_le_mul_of_nonneg_left ht (by positivity))
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  linarith only [he,hu]

theorem bill (h : Frame x L a w) {f : Site L → ℝ}
    (hf : ∀ p, band x a w p → |f p| ≤ C*major a w p) :
    ∑ p ∈ selected x a w L, axis p * (f p)^2 ≤
      500000000*C^2*budget a^3*w*𝑽 := by
  have he (p : Site L) (hp : p ∈ selected x a w L) :
      axis p * (f p)^2 ≤ C^2*budget a^2 * (Track.weight w p / axis p) := by
    have hu := (mem_filter.mp hp).2
    have hr := h.ap.trans_le hu.1
    rw [←sq_abs]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hf p hu) 2) hr.le).trans_eq ?_
    rw [major,faded,Track.weight]
    field_simp
  refine (sum_le_sum he).trans ?_
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left (tax h) (by positivity : 0 ≤ C^2*budget a^2)).trans_eq (by ring)

end Bristle
end Moat
