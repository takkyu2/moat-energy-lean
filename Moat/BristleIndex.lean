module

public import Moat.BristleFrame

/-! # Resolvent scales attached to the enlarged tube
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

def floor (a w : ℝ) (p : Site L) := max (a*w) (height p)
def heightMax (a w : ℝ) (p : Site L) := max (floor a w p) w
def distance (a w : ℝ) (p : Site L) := PairLog.depth (floor a w p) (𝑺+ -p)

omit [NeZero L] in
theorem lower (a w : ℝ) (p q : Site L) : floor a w p ≤ distance a w p q :=
  le_max_left ..

variable (h : Frame x L a w)
include h

omit [NeZero L] in
theorem Frame.fp (p : Site L) : 0 < floor a w p := (mul_pos h.ap h.width).trans_le (le_max_left ..)

omit [NeZero L] in
theorem Frame.thick : w ≤ 1/x*w :=
  le_mul_of_one_le_left h.width.le ((one_le_div h.pos).mpr h.one)

omit [NeZero L] in
theorem Frame.hi (hp : band x a w p) : heightMax a w p ≤ (1/x)*w :=
  max_le (max_le (mul_le_mul_of_nonneg_right
    (by linarith only [h.small,h.outer,h.bound]) h.width.le) hp.2) h.thick

omit [NeZero L] in
theorem Frame.square (hp : band x a w p) :
    floor a w p ≤ (axis p)^2 :=
  (le_max_left ..).trans ((h.hi hp).trans (h.depth hp))

omit [NeZero L] in
theorem Frame.edge (hp : a ≤ axis p) : w^2 * cost (momentum p) ≥ (a*w)^2 := by
  have hu : a^2 ≤ a := by nlinarith only [h.ap,h.small]
  rw [mul_pow,mul_comm (a^2)]
  exact mul_le_mul_of_nonneg_left (hu.trans (hp.trans (J_le_cost (momentum p)))) (sq_nonneg _)

omit [NeZero L] in
theorem Frame.guard (hp : a ≤ axis p) :
    floor a w p^2 ≤ 𝑫 p := by
  unfold floor TripleSquare.dispersion
  rcases le_total (a*w) (height p) with he|he
  · rw [max_eq_right he,show height p = |Duet.band p| from rfl,sq_abs]
    exact le_add_of_nonneg_right (Plume.positive w _)
  rw [max_eq_left he]
  exact (h.edge hp).trans (le_add_of_nonneg_left (sq_nonneg _))

omit [NeZero L] in
theorem Frame.distance_le (hp : a ≤ axis p) (q : Site L) :
    distance a w p q ^ 2 ≤ 𝓖 q p := by
  have he (k : Site L) : height k ^ 2 ≤ 𝑫 k := by
    rw [show height k = |Duet.band k| from rfl,sq_abs,TripleSquare.dispersion]
    exact le_add_of_nonneg_right (Plume.positive w _)
  have hv (k : Site L) : 0 ≤ 𝑫 k := (sq_nonneg _).trans (he k)
  rw [distance,PairLog.depth,show 𝑺+ -p-q = 𝑺-q-p by abel,TripleSquare.legs]
  rcases le_total (max (height q) (height (𝑺-q-p))) (floor a w p) with h₀|h₀
  · rw [max_eq_left h₀]
    linarith only [hv q,hv (𝑺-q-p),h.guard hp]
  rw [max_eq_right h₀]
  rcases le_total (height q) (height (𝑺-q-p)) with h₁|h₁
  · rw [max_eq_right h₁]
    linarith only [hv q,hv p,he (𝑺-q-p)]
  rw [max_eq_left h₁]
  linarith only [he q,hv p,hv (𝑺-q-p)]

theorem Frame.fine_floor (p : Site L) : 1 ≤ floor a w p * L :=
  h.unit.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))

end Bristle
end Moat
