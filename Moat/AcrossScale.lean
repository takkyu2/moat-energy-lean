module

public import Moat.AcrossWindow
public import Moat.ChordExtension

/-! # Rescaling by the transverse component of total momentum before extension
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Across
open Moat.Chords Moat.Side
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {d t r u v : ℝ}


def scale (d : ℝ) (P : Site L) := d+|s P.2|

def datum (d : ℝ) (k l : Site L) := scale d (k+l) * cross d k l

omit [NeZero L] in
theorem scale_le (d : ℝ) (P : Site L) : d ≤ scale d P := le_add_of_nonneg_right (abs_nonneg _)

omit [NeZero L] in
theorem scale_step (d : ℝ) (P Q : Site L) : |scale d P - scale d Q| ≤ gap P Q := by
  rw [scale,scale,add_sub_add_left_eq_sub]
  exact (abs_abs_sub_abs_le ..).trans (gap_s ..)

theorem Active.scale_upper (hd : 0 < d) (ha : Active d k l) :
    scale d (k+l) ≤ 2*|s l.2| := by
  rw [scale,Prod.snd_add,(trig_sum k.2 l.2).2]
  have h₁ : |s k.2*c l.2| ≤ |s k.2| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (c_range _)
  have h₂ : |c k.2*s l.2| ≤ |s l.2| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (c_range _)
  linarith only [hd,ha.1,ha.2,h₁,h₂,abs_add_le (c k.2*s l.2) (s k.2*c l.2)]

theorem Active.scale_lower (ha : Active d k l)
    (ht : t ≤ 1/100) (hk : Thin t k) :
    |s l.2| ≤ 4*scale d (k+l) := by
  have hh : |s k.2| ≤ 1/4 := by linarith [ha.1,ha.2,s_range l.2]
  have hx : 1/2 ≤ c k.2 := by
    nlinarith only [(cos_y ht hk).2.1,pow_le_pow_left₀ (abs_nonneg _) hh 2]
  have he := mul_le_mul_of_nonneg_right hx (abs_nonneg (s l.2))
  have hy := abs_sub (s (k.2+l.2)) (s k.2*c l.2)
  rw [show s (k.2+l.2) - s k.2*c l.2 = c k.2*s l.2 by rw [(trig_sum ..).2];ring,
    abs_mul,abs_of_nonneg (by linarith : 0 ≤ c k.2),abs_mul] at hy
  unfold scale
  rw [Prod.snd_add]
  linarith only [he,hy,mul_le_of_le_one_right (abs_nonneg (s k.2)) (c_range l.2),
    ha.1,abs_nonneg (s (k.2+l.2))]

omit [NeZero L] in
theorem Active.ratio (hd : 0 < d) (ha : Active d k l) :
    0 < |s l.2| ∧ |s k.2| ≤ |s l.2|/4 := by
  constructor <;> linarith only [hd,ha.1,ha.2]

theorem Active.control (hd : 0 < d) (ha : Active d k l) (ht : 0 ≤ t)
    (hk : Thin t k) (hl : Thin t l) (hk' : Thin t k') (hl' : Thin t l')
    (hp : gap (k+l) (k'+l') ≤ t) :
    d * scale d (k+l) * |cross d k l-cross d k' l'| ≤ 220000*t := by
  obtain ⟨hr,hu⟩ := ha.ratio hd
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (ha.scale_upper hd) hd.le) (abs_nonneg _)).trans ?_
  by_cases h : 300*t ≤ |s l.2|^2
  · have he (p q : Site L) (hh : |s l.2| * (|s k.2-s p.2|+|s l.2-s q.2|) ≤ 110000*t) :
        d*(2*|s l.2|)*|cross d k l-cross d p q| ≤ 220000*t := by
      linarith only [hh,mul_le_mul_of_nonneg_left (cross_step hd k l p q) hr.le]
    rcases matching_any hr ht h hk hl hu rfl hk' hl' hp with hh|hh
    · exact he _ _ hh
    rw [cross_flip d k' l']
    exact he _ _ hh
  have hb : |cross d k l-cross d k' l'| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [cross_range d k l,cross_range d k' l']
  refine (mul_le_of_le_one_right (by positivity) hb).trans ?_
  linarith only [h,ht,mul_le_mul_of_nonneg_right ha.2 hr.le]

theorem datum_increment (hd : 0 < d) (hd' : d ≤ 1) (k l k' l' : Site L)
    (ht : 0 ≤ t) (hk : Thin t k) (hl : Thin t l) (hk' : Thin t k') (hl' : Thin t l')
    (hp : gap (k+l) (k'+l') ≤ t) :
    datum d k l - datum d k' l' ≤ 300000/d*t := by
  by_cases he : cross d k l = 0
  · have h : 0 < scale d (k'+l') := hd.trans_le (scale_le ..)
    rw [datum,he,mul_zero,datum]
    exact (sub_nonpos.mpr (mul_nonneg h.le (cross_range ..).1)).trans (by positivity)
  have hh : d*scale d (k+l)*|cross d k l-cross d k' l'| ≤ 220000*t := by
    rcases active_of_ne hd he with ha|ha
    · exact ha.control hd ht hk hl hk' hl' hp
    rw [add_comm k l,cross_flip d k l]
    rw [add_comm k l] at hp
    exact ha.control hd ht hl hk hk' hl' hp
  have hm := (abs_le.mp ((scale_step d _ _).trans hp)).2
  have hf := mul_le_mul hm (cross_range d k' l').2 (cross_range ..).1 ht
  have hs := hd.trans_le (scale_le d (k+l))
  rw [div_mul_eq_mul_div,le_div_iff₀ hd,datum,datum]
  linarith only [ht,hh,mul_le_mul_of_nonneg_left hf hd.le,
    mul_le_mul_of_nonneg_right hd' ht,mul_le_mul_of_nonneg_left
      (le_abs_self (cross d k l-cross d k' l')) (mul_pos hd hs).le]

theorem compatible (hd : 0 < d) (hd' : d ≤ 1) :
    Compatible (L:=L) (300000/d) (datum d) := by
  refine ⟨fun k l => mul_nonneg (hd.le.trans (scale_le ..)) (cross_range ..).1,?_⟩
  intro k l k' l'
  let z := radius k l + radius k' l' + gap (k+l) (k'+l')
  have hh : 0 ≤ z := add_nonneg (add_nonneg (radius_nonneg ..) (radius_nonneg ..)) (gap_nonneg ..)
  have hf : gap (k+l) (k'+l') ≤ z := le_add_of_nonneg_left
    (add_nonneg (radius_nonneg ..) (radius_nonneg ..))
  have h : Thin z k ∧ Thin z l ∧ Thin z k' ∧ Thin z l' := by
    change height k ≤ z ∧ height l ≤ z ∧ height k' ≤ z ∧ height l' ≤ z
    unfold z radius
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [height_nonneg k,height_nonneg l,
      height_nonneg k',height_nonneg l',gap_nonneg (k+l) (k'+l')]
  rw [abs_le]
  refine ⟨?_,datum_increment hd hd' k l k' l' hh h.1 h.2.1 h.2.2.1 h.2.2.2 hf⟩
  exact neg_le.mpr ((neg_sub ..).trans_le (datum_increment hd hd' k' l' k l hh h.2.2.1 h.2.2.2
    h.1 h.2.1 ((gap_comm ..).trans_le hf)))

end Across
end Moat
