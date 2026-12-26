module

public import Moat.AcrossLocal
public import Moat.SideMasks

/-! # Summable support of the crossed comparison
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Across
open Moat.Chords Moat.Side
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {d t r u v : ℝ}


def gauge (d t : ℝ) (k : Site L) := d + Side.weight d t k 0

def limit (d t r : ℝ) (k : Site L) :=
  min (100000000000*cap d r) (10000000000*r/d^2 * gauge d t k)

omit [NeZero L] in
theorem gauge_pos (hd : 0 < d) (t : ℝ) (k : Site L) : 0 < gauge d t k :=
  add_pos_of_pos_of_nonneg hd (Side.weight_nonneg hd ..)

omit [NeZero L] in
theorem limit_pos (hd : 0 < d) (t : ℝ) (hr : 0 ≤ r) (k : Site L) :
    0 ≤ limit d t r k := by
  have := cap_nonneg d hr
  have := gauge_pos hd t k
  unfold limit
  positivity

theorem gauge_sum (hd : 0 < d) (hd' : d ≤ 1/1000) (ht : 0 < t)
    (hL : 1 ≤ t*L) :
    ∑ k ∈ shell L (3*t), gauge d t k ^ 2 ≤ 1000*t*volume L * (factor d t)^2 := by
  have hv := volume_pos L
  have hs := shell_card (by positivity : 0 ≤ 3*t) (by linarith : 1 ≤ 3*t*L)
  have he : d^2 ≤ (factor d t)^2 := by
    unfold factor
    split
    · rw [sq_sqrt hd.le]
      nlinarith
    nlinarith
  have hh (k : Site L) : gauge d t k^2 ≤ 2*d^2 + 2*Side.weight d t k 0 ^2 := by
    unfold gauge
    linarith only [sq_nonneg (d-Side.weight d t k 0)]
  refine (sum_le_sum fun k _ => hh k).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
  linarith only [weight_sum hd hd' ht hL (0:Site L),
    mul_le_mul hs he (sq_nonneg d) (by positivity),show 0 ≤ t*volume L*(factor d t)^2 by positivity]

theorem limit_sum (hd : 0 < d) (hd' : d ≤ 1/1000) (ht : 0 < t)
    (hL : 1 ≤ t*L) (hr : 0 ≤ r) :
    ∑ k ∈ shell L (3*t), (limit d t r k)^2 ≤
      (100000000000*r/d^2)^2 * (400*t*volume L*(factor d t)^2) := by
  have hv := volume_pos L
  refine le_trans (b:=(10000000000*r/d^2)^2 * (1000*t*volume L*(factor d t)^2)) ?_ ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (gauge_sum hd hd' ht hL) (sq_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [←mul_pow]
    exact pow_le_pow_left₀ (limit_pos hd t hr _) (min_le_right ..) 2
  rw [show 100000000000*r/d^2 = 10*(10000000000*r/d^2) by ring]
  linarith only [show 0 ≤ (10000000000*r/d^2)^2 * (t*volume L*(factor d t)^2) by positivity]

omit [NeZero L] in
theorem gauge_lower (hd : 0 < d) (he : 100000000*t ≤ d^2 → |s k.2| ≤ 10*scale d (k+l)) :
    d ≤ 20 * scale d (k+l) * gauge d t k := by
  have hs := hd.trans_le (scale_le d (k+l))
  unfold gauge Side.weight
  split
  · rename_i ht
    have hn := he ht
    rw [inverseBand,show s (0 : Site L).2 = 0 by simp [s,angle], sub_zero]
    split
    · have hh : d+|s k.2| ≤ 11 * scale d (k+l) := by linarith [scale_le d (k+l)]
      refine le_trans (b:=20 * scale d (k+l) * (d * (1/(d+|s k.2|)))) ?_
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hd.le) (by positivity))
      field_simp
      linarith
    rename_i h
    rw [mul_zero,add_zero]
    exact le_mul_of_one_le_left hd.le (by linarith)
  exact (scale_le d (k+l)).trans <| by nlinarith only [hs,mul_pos hs hd]

omit [NeZero L] in
theorem limit_bound (hd : 0 < d) (hr : 0 ≤ r)
    (hu : |u| ≤ 1) (hb : d*scale d (k+l)*|u| ≤ 12000000*r)
    (he : u ≠ 0 → 100000000*t ≤ d^2 → |s k.2| ≤ 10*scale d (k+l)) :
    |u| ≤ limit d t r k := by
  by_cases hz : u = 0
  · rw [hz,abs_zero]
    exact limit_pos hd t hr k
  have hg := gauge_pos hd t k
  have ha := gauge_lower hd (he hz)
  unfold limit cap
  rw [le_min_iff,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 100000000000),le_min_iff,
    ←mul_div_assoc,le_div_iff₀ (by positivity),div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  refine ⟨⟨by linarith,?_⟩,?_⟩
  · linarith only [hb,hr,mul_le_mul_of_nonneg_right (scale_le d (k+l))
      (mul_nonneg hd.le (abs_nonneg u))]
  linarith only [mul_le_mul_of_nonneg_right hb hg.le,
    mul_le_mul_of_nonneg_right ha (mul_nonneg hd.le (abs_nonneg u)),mul_nonneg hr hg.le]

theorem comparison (hd : 0 < d) (hd' : d ≤ 1) (ht : 0 ≤ t)
    (hk : Thin (3*t) k) (hl : Thin t l) :
    |cross d k l-lift d (k+l)| ≤ limit d t t k := by
  apply limit_bound hd ht
  · rw [abs_le]
    constructor <;> linarith only [cross_range d k l,lift_range hd hd' (k+l)]
  · have he : radius k l ≤ 4*t :=
      (add_le_add (show height k ≤ _ from hk) (show height l ≤ _ from hl)).trans_eq (by ring)
    linarith only [lift_recover hd hd' k l,he,ht]
  intro hn ht'
  by_cases hx : cross d k l = 0
  · exact nearby_lift hd hd' ht ht' hk hl (by rw [gap_zero];positivity)
      (show lift d (k+l) ≠ 0 from fun hh => hn (by rw [hx,hh,sub_zero]))
  exact nearby_raw hd hd' ht ht' hk hl (hk.trans (by linarith)) (hl.trans (by linarith))
    (by rw [gap_zero];positivity) hx

theorem motion (hd : 0 < d) (hd' : d ≤ 1) (hr : 0 ≤ r) (hrt : r ≤ t)
    (hk : Thin (3*t) k) (hl : Thin t l) {P : Site L} (hp : gap (k+l) P ≤ 16*r) :
    |lift d (k+l)-lift d P| ≤ limit d t r k := by
  have ht := hr.trans hrt
  apply limit_bound hd hr
  · rw [abs_le]
    constructor <;> linarith only [lift_range hd hd' (k+l),lift_range hd hd' P]
  · linarith only [lift_move hd hd' (k+l) P,hp,hr]
  intro hn ht'
  by_cases hx : lift d (k+l) = 0
  · exact nearby_lift hd hd' ht ht' hk hl (by linarith : gap (k+l) P ≤ 32*t)
      (fun hh => hn (by rw [hx,hh,sub_zero]))
  exact nearby_lift hd hd' ht ht' hk hl (by rw [gap_zero];positivity) hx

end Across
end Moat
