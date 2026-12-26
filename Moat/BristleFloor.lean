module

public import Moat.BristleReach

/-! # Two applications of a uniform lower bound on the trimer energy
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

theorem priced (hm : 0 < m) (hl : ∀ q, 𝓕 q → m ≤ 𝓖 q p) :
    |𝓔 𝓩 p| ≤ 2048000*w/m := by
  have hw := h.width
  have hv := volume_pos L
  have he (q : Site L) : |𝓩 q/𝓖 q p| ≤ 64/m*Track.weight w q := by
    have hr := Track.weight_pos w q
    by_cases hq : 𝓕 q
    · rw [abs_div,abs_of_nonneg (legs_pos w q p),div_mul_eq_mul_div]
      exact div_le_div₀ (by positivity) (zed_radial h.ap hw q) hm (hl q hq)
    rw [zed_zero hq,zero_div,abs_zero]
    positivity
  rw [TripleSquare.exchange,abs_div,abs_of_pos hv,div_le_iff₀ hv]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun q _ => he q)).trans ?_)
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left (all_weight hw (enough h.toScale))
    (by positivity : 0 ≤ 64/m)).trans_eq (by ring)

theorem ice (hd : Tame C d) (hc : C ≤ 1/x) (hp : axis p < a)
    (hn : ¬closeToTip x w (p-𝑺)) :
    |𝓗 p| ≤ 10^105*w/(a^4*reach w p^2) := by
  have ha := h.ap
  have hw := h.width
  have hr : 0 < reach w p := Loom.radius_pos hw _
  have he := priced h (show 0 < a^4*reach w p^2/10^98 by positivity)
    (fun q hq => (div_le_iff₀ (by norm_num)).mpr
      ((lower_g h hp hq).trans_eq (mul_comm ..)))
  rw [remote h hd hc hn (fun hb => hp.not_ge hb.1),thin h hd hc hp,mul_zero,add_zero,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤2)).trans ?_
  field_simp
  norm_num

theorem tall (hp : a^2 ≤ height p) (hb : w ≤ height p) :
    |𝓔 𝓩 p| ≤ 4096000/a^2*faded w p := by
  have ha := h.ap
  have hw := h.width
  have hr := hw.trans_le hb
  have he (q : Site L) (_ : 𝓕 q) : height p^2 ≤ 𝓖 q p := by
    unfold TripleSquare.legs
    linarith only [kinetic w p,kinetic_pos w q,kinetic_pos w (𝑺-q-p)]
  refine (priced h (pow_pos hr 2) he).trans ?_
  unfold faded
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg a),
    mul_le_mul_of_nonneg_right hp hr.le]

end Bristle
end Moat
