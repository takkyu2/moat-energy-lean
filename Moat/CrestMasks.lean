module

public import Moat.CrestAdjust

/-! # Simultaneous control of the uniform cap and the angular integral
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Crest
open Moat.Chords Moat.Side Moat.Window
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {t σ d u v D : ℝ}
open Moat.Spectral
def envelope (d t r : ℝ) := allowance (L:=L) (broad d t) t (stretch d t r)

omit [NeZero L] in
theorem envelope_pos (hd : 0 < d) (hd' : d ≤ 1/1000) {r : ℝ} (hr : 0 ≤ r)
    (t : ℝ) (k l : Site L) : 0 ≤ envelope d t r k l :=
  allowance_pos (hd.trans_le (widen hd' t)) (stretch_pos _ _ hr) t k l

omit [NeZero L] in
theorem envelope_max (hd : 0 < d) (hd' : d ≤ 1/1000) {r : ℝ} (hr : 0 ≤ r)
    (t : ℝ) (k l : Site L) : envelope d t r k l ≤ 100000000000 * cap d r :=
  (allowance_uniform (hd.trans_le (widen hd' t)) (stretch_pos _ _ hr) t k l).trans_eq
    (by rw [cap_eq hd hd'])

theorem envelope_sum (hd : 0 < d) (hd' : d ≤ 1/1000)
    (ht : 0 < t) (hL : 1 ≤ t*L) {r : ℝ} (hr : 0 ≤ r) (q : Site L) :
    ∑ k ∈ shell L (3*t), (envelope d t r k q)^2 ≤
      (100000000000*r/d^2)^2 * (400*t*volume L*(gain d t)^2) := by
  have hb := hd.trans_le (widen hd' t)
  refine (allowance_sum hb (upper ..) ht hL (stretch_pos d t hr) q).trans_eq ?_
  rw [gain,stretch]
  field_simp

theorem form_error (hσ : σ^2 = 1) (hd : 0 < d) (hd' : d ≤ 1/1000) (ht : 0 ≤ t)
    (hk : Thin (3*t) k) (hl : Thin t l) :
    (∑ i, ∑ j, |(formMask L σ d - liftedMask L σ d) i j k l|) ≤ envelope d t t k l := by
  refine (count_err (fun i j => formMask L σ d i j k l)
    (fun i j => liftedMask L σ d i j k l) (count_form σ hd k l)
    (count_lifted hd hd' hσ k l) (show 0 ≤ envelope d t t k l /100
      from div_nonneg (envelope_pos hd hd' ht ..) (by norm_num)) (fun i j => ?_)).trans_eq (by ring)
  have he := (pattern_compatible hσ hd hd' (good i) (good j)).error
    (rate_pos hd _ _).le k l
  have hr : radius k l ≤ 4*t :=
    (add_le_add (show height k ≤ _ from hk) (show height l ≤ _ from hl)).trans_eq (by ring)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 100),mul_comm]
  refine offset (u:=point i) (v:=point j) hd hd' ht ?_ ?_ ?_
  · exact ((abs_sub ..).trans (add_le_add (pattern_bound ..) (lifted_bound hσ hd hd' i j k l))).trans_eq
      (by norm_num)
  · exact he.trans ((mul_le_mul_of_nonneg_left hr
      (mul_nonneg (by norm_num) (rate_pos hd _ _).le)).trans (by linarith only [mul_nonneg (rate_pos hd (point i) (point j)).le ht]))
  intro hn ht'
  by_cases hx : formMask L σ d i j k l ≠ 0
  · exact close_le (raw_close hd hd' (good i) (good j) hx) (widen hd' t)
  exact supported hσ hd (widen hd' t) (upper ..) (good i) (good j) ht ht' hk hl
    (by rw [gap_zero];positivity : gap (k+l) (k+l) ≤ 32*t)
    (show liftedMask L σ d i j k l ≠ 0 from fun hy => hn
      (sub_eq_zero.mpr ((not_ne_iff.mp hx).trans hy.symm)))

theorem lifted_shift (hσ : σ^2 = 1) (hd : 0 < d) (hd' : d ≤ 1/1000)
    {r : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t)
    (hk : Thin (3*t) k) (hl : Thin t l) {z : Site L} (hz : Tiny (4*r) z) :
    (∑ i, ∑ j, |liftedMask L σ d i j k l - liftedMask L σ d i j (k+z) l|) ≤
      envelope d t r k l := by
  refine (count_err (fun i j => liftedMask L σ d i j k l)
    (fun i j => liftedMask L σ d i j (k+z) l) (count_lifted hd hd' hσ k l)
    (count_lifted hd hd' hσ (k+z) l) (show 0 ≤ envelope d t r k l /100
      from div_nonneg (envelope_pos hd hd' hr ..) (by norm_num)) (fun i j => ?_)).trans_eq (by ring)
  have hg : gap (k+l) (k+z+l) ≤ 16*r := by
    rw [add_right_comm k z l,gap_comm]
    exact (gap_tiny _ hz).trans_eq (by ring)
  have ht := hr.trans hrt
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 100),mul_comm]
  refine offset (u:=point i) (v:=point j) hd hd' hr ?_ ?_ ?_
  · exact ((abs_sub ..).trans (add_le_add
      (lifted_bound hσ hd hd' i j k l) (lifted_bound hσ hd hd' i j (k+z) l))).trans_eq (by norm_num)
  · exact (extend_lip (rate_pos hd _ _).le _ _ _).trans ((mul_le_mul_of_nonneg_left hg
      (mul_nonneg (by norm_num) (rate_pos hd _ _).le)).trans_eq (by ring))
  intro hn ht'
  by_cases hx : liftedMask L σ d i j k l ≠ 0
  · exact supported hσ hd (widen hd' t) (upper ..) (good i) (good j) ht ht' hk hl
      (by rw [gap_zero];positivity : gap (k+l) (k+l) ≤ 32*t) hx
  have hh : liftedMask L σ d i j (k+z) l ≠ 0 := by
    intro hy
    rw [not_ne_iff.mp hx,hy,sub_zero] at hn
    contradiction
  exact supported hσ hd (widen hd' t) (upper ..) (good i) (good j) ht ht' hk hl
    (by linarith : gap (k+l) (k+z+l) ≤ 32*t) hh

theorem lifted_average (hσ : σ^2=1) (hd : 0 < d) (hd' : d ≤ 1/1000)
    {r : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t)
    (hk : Thin (3*t) k) (hl : Thin t l)
    {Z : Finset (Site L)} (hz : 0 < (Z.card:ℝ)) (hm : ∀ z ∈ Z, Tiny (4*r) z) :
    (∑ i, ∑ j, |(liftedMask L σ d - smear Z (liftedMask L σ d)) i j k l|) ≤
      envelope d t r k l :=
  vector_average hz _ k l _ fun z h => lifted_shift hσ hd hd' hr hrt hk hl (hm z h)

end Crest
end Moat
