module

public import Moat.BristlePay

/-! # Absolute marginal of the signed scattered kernel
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

theorem absolute_major (f : Site L → ℝ) :
    Duet.first (Moss.absolute (star x a w 𝓠 f)) ≤
      Duet.first (Duet.marginal (star x a w 𝓠 fun p => |f p|)) := by
  have hv := volume_pos L
  have hw := h.width
  have he : (fun i j => |seed x a w 𝓠 f i j|) = seed x a w 𝓠 fun p => |f p| := by
    funext i j
    unfold seed
    split
    · rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < w/(2*𝑽)),
        abs_of_nonneg (show 0 ≤ 𝓠 i j from Scatter.prob_nonneg ..)]
    exact abs_zero
  apply mul_le_mul_of_nonneg_left _ hv.le
  refine sum_le_sum fun p _ => pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) ?_ _
  refine sum_le_sum fun i _ => ?_
  exact (Loom.unsigned 𝑺 (seed x a w 𝓠 f) i p).trans_eq (by rw [he];rfl)

omit h in
theorem initial_first (f : Site L → ℝ) :
    Duet.first (fun p => w/𝑽 * (if band x a w p then f p else 0)) =
      w^2/𝑽 * ∑ p ∈ 𝓐, f p^2 := by
  have hv := volume_pos L
  rw [Duet.first,selected,sum_filter,mul_sum,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  split
  · field_simp
  ring

theorem absolute_bound (f : Site L → ℝ) :
    Duet.first (Moss.absolute (star x a w 𝓠 f)) ≤
      4*w^2/𝑽 * ∑ p ∈ 𝓐, f p^2 := by
  have hv := volume_pos L
  have hw := h.width
  have hx := h.pos
  refine (absolute_major h f).trans ?_
  let g := fun p => |f p|
  have he : Duet.marginal (star x a w 𝓠 g) =
      (fun p => w/𝑽 * (if band x a w p then g p else 0)) + side x a w 𝓠 g :=
    funext (marginal (probability_sum h))
  rw [he]
  refine (Loom.first_pair _ _).trans ?_
  rw [initial_first]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (side_bound h (probability_sq h))) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  simp only [g,sq_abs]
  have hu : 102400*w^3/(x^101*𝑽) ≤ w^2/𝑽 := by
    field_simp
    exact (mul_le_mul_of_nonneg_left h.high (by norm_num : (0:ℝ)≤102400)).trans h.drop
  rw [←add_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [hu,show 4*w^2/𝑽=4*(w^2/𝑽) by ring])
    (sum_nonneg fun _ _ => sq_nonneg _)

theorem absolute (hd : Tame C d) (hc : C ≤ 1/x) (ht : |(t/w)^2/2-log (1/w)| ≤ 1) :
    Duet.first (Moss.absolute (star x a w 𝓠 (rest (L:=L) x a w t b d))) ≤
      4*indexCost b C a/a*w^3 := by
  have hv := volume_pos L
  have hw := h.width
  have ha := h.ap
  exact (absolute_bound h _).trans ((mul_le_mul_of_nonneg_left (unweighted h hd hc ht)
    (by positivity : 0 ≤ 4*w^2/𝑽)).trans_eq (by field_simp))

end Bristle
end Moat
