module

public import Moat.BristleBill

/-! # Controlling the finite part at the angular scale of the row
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

theorem log_bound (ha : 0 < a) (hu : a ≤ 1/8) (hl : a ≤ m) (hh : m ≤ 36/a^2) :
    |log m| ≤ 40*budget a := by
  have hm := ha.trans_le hl
  have ht : 0 ≤ log (1/a) := log_nonneg ((one_le_div ha).mpr (by linarith))
  have hd := log_le_log ha hl
  have he := log_le_log hm hh
  rw [log_div (by norm_num : (36:ℝ)≠0) (by positivity),log_pow] at he
  rw [budget,one_div,log_inv,abs_le]
  rw [one_div,log_inv] at ht
  norm_num at he
  constructor <;> linarith only [hd,he,ht,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<36)]

theorem regular_finite {q : Momentum} (ha : 0 < a) (hu : a ≤ 1/8)
    (hq : q ∈ curve) (hj : a ≤ J q) (ht : |t| ≤ 2*(1/a)) :
    |Gauge.finite q t| ≤ (residualC+40)*budget a/J q := by
  have hp := ha.trans_le hj
  have hv := residualC_pos
  have hd : 1+|log (J q)| ≤ budget a := by
    rw [budget,one_div,log_inv,abs_of_nonpos (log_nonpos hp.le (J_le _))]
    exact add_le_add le_rfl (neg_le_neg (log_le_log ha hj))
  have hl : a ≤ t^2+2*cost q := by linarith only [ha,hj,J_le_cost q,sq_nonneg t]
  have he : t^2+2*cost q ≤ 36/a^2 := by
    have h₀ := pow_le_pow_left₀ (abs_nonneg t) ht 2
    rw [sq_abs,mul_pow,div_pow,one_pow] at h₀
    have h₁ : 1 ≤ 1/a^2 := (one_le_div (by positivity)).mpr (by nlinarith)
    rw [show 36/a^2 = 36*(1/a^2) by ring]
    linarith only [h₀,h₁,cost_le q]
  rw [Gauge.finite,Melt.constantRow]
  have hπ : J q ≤ 2*π*J q := le_mul_of_one_le_left hp.le (by linarith [pi_gt_three])
  have hh := log_bound ha hu hl he
  refine (abs_sub ..).trans ?_
  rw [abs_div,abs_of_pos (hp.trans_le hπ)]
  refine (add_le_add ((finite_bound q hq hp).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd hv.le) hp.le))
    (div_le_div₀ ((abs_nonneg _).trans hh) hh hp hπ)).trans_eq ?_
  ring

end Bristle
end Moat
