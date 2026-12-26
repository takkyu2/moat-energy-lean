module

public import Moat.BristleWeighted

/-! # Column and reflected-column estimates for signed assignments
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
variable {f : Site L → ℝ} {P : Duet.Kernel L}
local notation "𝓐" => selected x a w L

def reflected (P : Duet.Kernel L) (p q : Site L) := P p (Weave.last 𝑺 p q)
def flow (x a w : ℝ) (P : Duet.Kernel L) (f : Site L → ℝ) (q : Site L) :=
  ∑ p ∈ selected x a w L, f p * P p q
def side (x a w : ℝ) (P : Duet.Kernel L) (f : Site L → ℝ) (q : Site L) :=
  (w/𝑽)*(flow x a w P f q + flow x a w (reflected P) f q)
def seed (x a w : ℝ) (P : Duet.Kernel L) (f : Site L → ℝ) (p q : Site L) :=
  if band x a w p then w/(2*𝑽) * (f p * P p q) else 0
def star (x a w : ℝ) (P : Duet.Kernel L) (f : Site L → ℝ) :=
  Weave.sweep 𝑺 (seed x a w P f)

omit [NeZero L] in
theorem full (x a w : ℝ) (P : Duet.Kernel L) (f : Site L → ℝ) :
    Duet.Full 𝑺 (star x a w P f) := Weave.symmetric ..

theorem row (hs : ∀ p, band x a w p → ∑ q, P p q = 1) (p : Site L) :
    Weave.row (seed x a w P f) p =
      w/(2*𝑽) * (if band x a w p then f p else 0) := by
  by_cases hp : band x a w p
  · simp only [Weave.row,seed,ite_eq_left hp,←mul_sum,hs p hp,mul_one]
  simp [Weave.row,seed,hp]

theorem col (x a w : ℝ) (P : Duet.Kernel L) (f : Site L → ℝ) (q : Site L) :
    Weave.col (seed x a w P f) q = w/(2*𝑽)*flow x a w P f q := by
  simp only [Weave.col,seed,flow,selected,mul_sum,sum_filter,mul_ite,mul_zero]

theorem tail (x a w : ℝ) (P : Duet.Kernel L) (f : Site L → ℝ) (q : Site L) :
    Weave.tail 𝑺 (seed x a w P f) q = w/(2*𝑽)*flow x a w (reflected P) f q :=
  col x a w (reflected P) f q

theorem marginal (hs : ∀ p, band x a w p → ∑ q, P p q = 1) (p : Site L) :
    Duet.marginal (star x a w P f) p =
      w/𝑽 * (if band x a w p then f p else 0) + side x a w P f p := by
  rw [star,Weave.marginal_sweep,row hs,col,tail,side]
  ring

theorem flow_sum (h : Frame x L a w)
    (hs : ∀ p, band x a w p → ∑ q, P p q^2 ≤ 4/(x^100*𝑽)) :
    ∑ q, (flow x a w P f q)^2 ≤
      25600*w/x^101 * ∑ p ∈ 𝓐, f p^2 := by
  have he (q : Site L) : flow x a w P f q ^ 2 ≤
      (∑ p ∈ 𝓐, f p^2) * ∑ p ∈ 𝓐, P p q^2 :=
    sum_mul_sq_le_sq_mul_sq _ f (fun p => P p q)
  have hv := volume_pos L
  have hx := h.pos
  have hw := h.width
  refine (sum_le_sum (s:=univ) fun q _ => he q).trans ?_
  rw [←mul_sum,sum_comm,mul_comm (25600*w/x^101)]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => sq_nonneg _)
  refine (sum_le_sum (s:=𝓐) fun p hp => hs p (mem_filter.mp hp).2).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (area h)
    (by positivity : 0 ≤ 4/(x^100*𝑽))).trans_eq (by field_simp;norm_num)

theorem side_bound (h : Frame x L a w)
    (hs : ∀ p, band x a w p → ∑ q, P p q^2 ≤ 4/(x^100*𝑽)) :
    Duet.first (side x a w P f) ≤
      102400*w^3/(x^101*𝑽) * ∑ p ∈ 𝓐, f p^2 := by
  have hv := volume_pos L
  have hx := h.pos
  have hw := h.width
  have hu (p) (hp : band x a w p) : ∑ q, reflected P p q^2 ≤ 4/(x^100*𝑽) := by
    unfold reflected
    rw [Weave.last_sum 𝑺 p (fun q => P p q^2)]
    exact hs p hp
  have he (u v : ℝ) : (u+v)^2 ≤ 2*(u^2+v^2) := by nlinarith only [sq_nonneg (u-v)]
  simp only [Duet.first,side,mul_pow,←mul_sum]
  have hh := sum_le_sum (s:=univ) fun q _ =>
    he (flow x a w P f q) (flow x a w (reflected P) f q)
  rw [←mul_sum,sum_add_distrib] at hh
  have ht := hh.trans (mul_le_mul_of_nonneg_left
    (add_le_add (flow_sum h hs) (flow_sum h hu)) (by norm_num))
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ht (sq_nonneg (w/𝑽))) hv.le).trans_eq (by field_simp;ring)

end Bristle
end Moat
