module

public import Moat.BristleMoment
public import Moat.BristleRays

/-! # Price and secondary contact of a signed correction in the enlarged tube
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

theorem price :
    TripleSquare.weight 𝑺 (Loom.tariff w) (star x a w 𝓠 f) ≤
      24*w^2/(𝑽*log (1/x)) * ∑ p ∈ 𝓐, axis p * f p^2 := by
  have hv := volume_pos L
  have hw := h.width
  have hx := h.pos
  have hl : 0 < log (1/x) := by linarith only [wide_log h]
  refine (Loom.weighted _ (Loom.tariff_nonneg w) _).trans ?_
  rw [Weave.price,selected,sum_filter,Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun p _ => ?_
  by_cases hp : band x a w p
  · have he := mul_le_mul_of_nonneg_left (moment h hp)
      (by positivity : 0 ≤ 6*𝑽*(w/(2*𝑽)*f p)^2)
    simp only [seed,ite_eq_left hp]
    refine le_trans (le_of_eq ?_) (he.trans_eq ?_)
    · simp only [mul_sum]
      exact sum_congr rfl fun q _ => by ring
    field_simp
    ring
  simp [seed,hp]

variable (hd : Tame C d) (hc : C ≤ 1/x) (ht : |(t/w)^2/2-log (1/w)| ≤ 1)
include hd hc ht

theorem cost :
    TripleSquare.weight 𝑺 (Loom.tariff w) (star x a w 𝓠 (rest (L:=L) x a w t b d)) ≤
      24*indexCost b C a/log (1/x) * w^3 := by
  have hv := volume_pos L
  have hl : 0 < log (1/x) := by linarith only [wide_log h]
  exact (price h).trans ((mul_le_mul_of_nonneg_left (weighted h hd hc ht)
    (by positivity : 0 ≤ 24*w^2/(𝑽*log (1/x)))).trans_eq (by field_simp))

theorem other_rows :
    Duet.first (side x a w 𝓠 (rest (L:=L) x a w t b d)) ≤
      x*indexCost b C a*w^3 := by
  have hv := volume_pos L
  have hw := h.width
  have hx := h.pos
  have ha := h.ap
  refine (side_bound h (probability_sq h)).trans ?_
  refine (mul_le_mul_of_nonneg_left (unweighted h hd hc ht) (by positivity)).trans ?_
  have hn : 102400*w ≤ x*x^101*a := by
    refine (mul_le_mul_of_nonneg_left h.high (by norm_num : (0:ℝ) ≤ 102400)).trans ?_
    refine (h.drop (i:=103)).trans ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h.ax (by positivity))
  have hi := index_pos h b C
  have he := mul_le_mul_of_nonneg_right
    (show 102400*w/(x^101*a) ≤ x from (div_le_iff₀ (by positivity)).mpr
      (hn.trans_eq (by ring))) (show 0 ≤ indexCost b C a*w^3 by positivity)
  refine le_trans (le_of_eq ?_) (he.trans_eq ?_)
  · field_simp
  ring

end Bristle
end Moat
