module

public import Moat.BristleScatter

/-! # The scattered leg has a small moment even with the artificial mass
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
local notation "𝓠" => probability x a w
local notation "𝓨" => Scatter.total (10/a) (1/x*w) (x^50) (x^10)
local notation "𝓥" => Weave.toll 𝑺 Weave.dispersion
local notation "𝓦" => Weave.toll 𝑺 (Loom.tariff w)
local notation "𝓐" => selected x a w L
variable {f : Site L → ℝ} {P : Duet.Kernel L}

variable (h : Frame x L a w)
include h

theorem enough (hp : band x a w p) : 𝑽 ≤ 𝓨 p :=
  (window_range h).room cauchy (h.scat hp) (span_log h) (pi_log h)

theorem probability_sum (p : Site L) (hp : band x a w p) : ∑ k, 𝓠 p k = 1 :=
  Scatter.prob_sum ((volume_pos L).trans_le (enough h hp))

theorem probability_sq (p : Site L) (hp : band x a w p) : ∑ k, 𝓠 p k^2 ≤ 4/(x^100*𝑽) := by
  have hh := (window_range h).mass (enough h hp)
  have hv := volume_pos L
  simp only [Weave.moment,one_mul,←pow_mul] at hh
  rw [←div_div,le_div_iff₀ hv,mul_comm];exact hh

theorem probability_rate (hp : band x a w p) :
    Weave.rate 𝑺 p 𝓠 ≤ 8*axis p/log (1/x) := by
  have hh := (window_range h).rate_le cauchy (h.scat hp) (span_log h) (pi_log h)
  rw [Scatter.jac,(Atlas.trig (dvd_trans (by decide : 2 ∣ 4) h.box) _).2] at hh
  have hu : 0 < log (1/x) := by linarith only [wide_log h]
  refine hh.trans ?_
  change 4*π*axis p/((1/2)^4*(32*log (1/x))) ≤ _
  rw [show (1/2)^4*(32*log (1/x)) = 2*log (1/x) by ring,←div_div]
  exact div_le_div_of_nonneg_right (by
    linarith only [mul_le_mul_of_nonneg_right pi_lt_four.le (axis_nonneg p)]) hu.le

omit h [NeZero L] in
theorem up (w : ℝ) (p : Site L) : Loom.tariff w p ≤ Weave.dispersion p + 17*w^2 := by
  rw [Loom.tariff,Weave.dispersion,TripleSquare.dispersion,Tiles.mass]
  linarith only [mul_le_mul_of_nonneg_left (cost_le (momentum p)) (sq_nonneg w)]

theorem freight (he : 𝓠 p k ≠ 0) : 𝓦 p k ≤ 2*𝓥 p k := by
  have hh := (window_range h).head_lower he
  have ht := pow_le_pow_left₀ (pow_nonneg h.pos.le _)
    (Scatter.Range.horiz_bound he) 2
  rw [sq_abs,←pow_mul,show (50:ℕ)*2=100 by decide] at ht
  have hm : 204*w^2 ≤ x^100 := (mul_le_mul_of_nonneg_left h.thin
    (by norm_num : (0:ℝ) ≤ 204)).trans h.drop
  unfold Weave.toll at *
  linarith only [ht,hh,hm,up w p,up w k,up w (Weave.last 𝑺 p k)]

theorem moment (hp : band x a w p) :
    𝑽 * (∑ k, 𝓦 p k * 𝓠 p k^2) ≤ 16*axis p/log (1/x) := by
  have he (k) : 𝓦 p k * 𝓠 p k^2 ≤ 2*(𝓥 p k * 𝓠 p k^2) := by
    by_cases hn : 𝓠 p k = 0
    · simp [hn]
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (freight h hn) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => he k) (volume_pos L).le).trans ?_
  rw [←mul_sum,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (probability_rate h hp) (by norm_num : (0:ℝ)≤2)).trans_eq
    (by ring)

end Bristle
end Moat
