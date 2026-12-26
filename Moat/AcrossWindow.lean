module

public import Moat.AcrossOrder

/-! # Lipschitz cutoffs and crossed angular pairs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Across
open Moat.Chords Moat.Side
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {d t r u v : ℝ}


def shade (d y : ℝ) := max (1-max (|y|/d-1) 0) 0

def near (d : ℝ) (k : Site L) := shade d (s k.2)
def far (d : ℝ) (k : Site L) := 1-near (8*d) k

def cross (d : ℝ) (k l : Site L) :=
  (near d k * far d l + near d l * far d k)/2

def Active (d : ℝ) (k l : Site L) :=
  |s k.2| ≤ 2*d ∧ 8*d ≤ |s l.2|

theorem shade_range (d y : ℝ) : 0 ≤ shade d y ∧ shade d y ≤ 1 := by
  exact ⟨le_max_right ..,max_le (sub_le_self _ (le_max_right ..)) zero_le_one⟩

theorem shade_core (hd : 0 < d) (hu : |u| ≤ d) : shade d u = 1 := by
  have hh := sub_nonpos.mpr ((div_le_one hd).mpr hu)
  rw [shade,max_eq_right hh,sub_zero,max_eq_left zero_le_one]

theorem shade_off (hd : 0 < d) (hu : 2*d ≤ |u|) : shade d u = 0 := by
  unfold shade
  apply max_eq_right
  exact sub_nonpos.mpr (le_trans (by linarith only [(le_div_iff₀ hd).mpr hu] :
    1 ≤ |u|/d-1) (le_max_left ..))

theorem shade_step (hd : 0 < d) (u v : ℝ) : |shade d u-shade d v| ≤ |u-v|/d := by
  unfold shade
  refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
  rw [sub_sub_sub_cancel_right,←sub_div,abs_div,abs_of_pos hd]
  exact div_le_div_of_nonneg_right (abs_abs_sub_abs_le ..) hd.le

omit [NeZero L] in
theorem far_range (d : ℝ) (k : Site L) : 0 ≤ far d k ∧ far d k ≤ 1 :=
  ⟨sub_nonneg.mpr (shade_range ..).2,sub_le_self _ (shade_range ..).1⟩

omit [NeZero L] in
theorem near_range (d : ℝ) (k : Site L) : 0 ≤ near d k ∧ near d k ≤ 1 := shade_range ..

omit [NeZero L] in
theorem cross_flip (d : ℝ) (k l : Site L) : cross d k l = cross d l k := by
  rw [cross,cross,add_comm]

omit [NeZero L] in
theorem cross_range (d : ℝ) (k l : Site L) : 0 ≤ cross d k l ∧ cross d k l ≤ 1 := by
  have he (k l : Site L) := mul_le_mul (near_range d k).2 (far_range d l).2
    (far_range d l).1 zero_le_one
  exact ⟨div_nonneg (add_nonneg (mul_nonneg (near_range ..).1 (far_range ..).1)
    (mul_nonneg (near_range ..).1 (far_range ..).1)) (by norm_num),
    by unfold cross;linarith only [he k l,he l k]⟩

omit [NeZero L] in
theorem active_of_ne (hd : 0 < d) (he : cross d k l ≠ 0) :
    Active d k l ∨ Active d l k := by
  have hh (k l : Site L) (hn : ¬ Active d k l) : near d k * far d l = 0 := by
    by_cases h : |s k.2| ≤ 2*d
    · have hx : |s l.2| ≤ 8*d := le_of_not_ge fun hy => hn ⟨h,hy⟩
      simp [far,near,shade_core (by positivity : 0 < 8*d) hx]
    simp [near,shade_off hd (le_of_not_ge h)]
  by_contra! h
  exact he (by rw [cross,hh k l h.1,hh l k h.2];norm_num)

omit [NeZero L] in
theorem product_step (hd : 0 < d) (k l k' l' : Site L) :
    d*|near d k*far d l-near d k'*far d l'| ≤ |s k.2-s k'.2|+|s l.2-s l'.2| := by
  have ha : |near d k - near d k'| ≤ |s k.2-s k'.2|/d := shade_step hd ..
  have hb : |far d l - far d l'| ≤ |s l.2-s l'.2|/d := by
    rw [far,far,sub_sub_sub_cancel_left,abs_sub_comm]
    exact (shade_step (by positivity : 0 < 8*d) _ _).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hd (by linarith))
  have hn := near_range d k'
  have hf := far_range d l
  rw [show near d k*far d l-near d k'*far d l' =
    (near d k-near d k')*far d l + near d k'*(far d l-far d l') by ring]
  refine (mul_le_mul_of_nonneg_left (abs_add_le ..) hd.le).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hn.1,abs_of_nonneg hf.1,mul_add]
  refine add_le_add ?_ ?_
  · rw [mul_comm d]
    exact (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (abs_nonneg _) hf.2).trans ha) hd.le).trans_eq
        (div_mul_cancel₀ _ hd.ne')
  rw [mul_comm d]
  exact (mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left (abs_nonneg _) hn.2).trans hb) hd.le).trans_eq
      (div_mul_cancel₀ _ hd.ne')

omit [NeZero L] in
theorem cross_step (hd : 0 < d) (k l k' l' : Site L) :
    d*|cross d k l-cross d k' l'| ≤ |s k.2-s k'.2|+|s l.2-s l'.2| := by
  rw [cross,cross,←sub_div,add_sub_add_comm,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (abs_add_le ..)
    (by norm_num : (0:ℝ) ≤ 2)) hd.le).trans ?_
  linarith only [product_step hd k l k' l',product_step hd l k l' k']

end Across
end Moat
