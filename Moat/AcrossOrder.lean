module

public import Moat.AcrossBalance
public import Moat.ChordMetric

/-! # Uniform recovery up to interchange, weighted by the remote sine
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Across
open Moat.Chords Moat.Side
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {d t r u v : ℝ}


omit [NeZero L] in
theorem split_sign (u v : ℝ) :
    |u-v| = abs (|u|-|v|) ∨ |u+v| = abs (|u|-|v|) := by
  rcases le_total 0 u with h|h <;> rcases le_total 0 v with g|g
  · left;rw [abs_of_nonneg h,abs_of_nonneg g]
  · right;rw [abs_of_nonneg h,abs_of_nonpos g,sub_neg_eq_add]
  · right;rw [abs_of_nonpos h,abs_of_nonneg g,←neg_add',abs_neg]
  left;rw [abs_of_nonpos h,abs_of_nonpos g,neg_sub_neg,abs_sub_comm]

omit [NeZero L] in
theorem signs_close (h : 0 ≤ r) (hm : r*|mid k.2 l.2-mid k'.2 l'.2| ≤ 8800*t)
    (hw : r*|half k.2 l.2-half k'.2 l'.2| ≤ 8800*t) :
    r*(|s k.2-s k'.2|+|s l.2-s l'.2|) ≤ 35200*t := by
  have he (k l : Site L) : mid k.2 l.2+half k.2 l.2 = s k.2 ∧
      mid k.2 l.2-half k.2 l.2 = s l.2 := by unfold mid half;constructor <;> ring
  have h₁ := abs_add_le (mid k.2 l.2-mid k'.2 l'.2) (half k.2 l.2-half k'.2 l'.2)
  have h₂ := abs_sub (mid k.2 l.2-mid k'.2 l'.2) (half k.2 l.2-half k'.2 l'.2)
  rw [sub_add_sub_comm,(he k l).1,(he k' l').1] at h₁
  rw [sub_sub_sub_comm,(he k l).2,(he k' l').2] at h₂
  linarith only [hm,hw,mul_le_mul_of_nonneg_left h₁ h,mul_le_mul_of_nonneg_left h₂ h]

def Match (r t : ℝ) (k l k' l' : Site L) :=
  r*(|s k.2-s k'.2|+|s l.2-s l'.2|) ≤ t ∨ r*(|s k.2-s l'.2|+|s l.2-s k'.2|) ≤ t

theorem matching (hr : 0 < r) (ht : 0 ≤ t) (ht' : 100*t ≤ r^2)
    (hk : Thin t k) (hl : Thin t l) (hu : |s k.2| ≤ r/4) (hv : |s l.2| = r)
    (hk' : Thin t k') (hl' : Thin t l') (hp : k+l = k'+l') :
    Match r (35200*t) k l k' l' := by
  have hh := recover_mean hr ht ht' hk hl hu hv hk' hl' hp
  obtain ⟨hm,hw⟩ := sine_estimate (by positivity : 0 ≤ 2*t) (initial ht ht' hk hl hu hv).2.1
    (by linarith only [hh,ht] : |mean k.2 l.2-mean k'.2 l'.2| ≤ 546*(2*t))
    (congrArg Prod.snd hp)
  have hr' : r ≤ 1 := hv.ge.trans (s_range _)
  have hx : r*|mid k.2 l.2-mid k'.2 l'.2| ≤ 8800*t :=
    (mul_le_of_le_one_left (abs_nonneg _) hr').trans (by linarith)
  have hb : r/4 ≤ |half k.2 l.2| := by
    rw [half,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hr,hu,hv,abs_sub_abs_le_abs_sub (s l.2) (s k.2),abs_sub_comm (s k.2) (s l.2)]
  have ha : r*abs (|half k.2 l.2|-|half k'.2 l'.2|) ≤ 8800*t := by
    rw [←sq_abs (half k.2 l.2),←sq_abs (half k'.2 l'.2),sq_sub_sq,abs_mul,
      abs_of_nonneg (show 0 ≤ |half k.2 l.2| + |half k'.2 l'.2| by positivity)] at hw
    linarith only [hw,mul_le_mul_of_nonneg_right
      (hb.trans (le_add_of_nonneg_right (abs_nonneg (half k'.2 l'.2))))
      (abs_nonneg (|half k.2 l.2|-|half k'.2 l'.2|))]
  rcases split_sign (half k.2 l.2) (half k'.2 l'.2) with h|h
  · exact Or.inl (signs_close hr.le hx (by rwa [h]))
  refine Or.inr (signs_close hr.le ?_ ?_)
  · rwa [show mid l'.2 k'.2 = mid k'.2 l'.2 by unfold mid;ring]
  rwa [show half l'.2 k'.2 = -half k'.2 l'.2 by unfold half;ring,sub_neg_eq_add,h]

omit [NeZero L] in
theorem gap_s (k l : Site L) : |s k.2-s l.2| ≤ gap k l :=
  le_trans (le_add_of_nonneg_left (abs_nonneg _)) (le_add_of_nonneg_left (step_nonneg ..))

theorem matching_any (hr : 0 < r) (ht : 0 ≤ t) (ht' : 300*t ≤ r^2)
    (hk : Thin t k) (hl : Thin t l) (hu : |s k.2| ≤ r/4) (hv : |s l.2| = r)
    (hk' : Thin t k') (hl' : Thin t l') (hp : gap (k+l) (k'+l') ≤ t) :
    Match r (110000*t) k l k' l' := by
  let w := k+l + -k'
  have hw : gap w l' ≤ 2*gap (k+l) (k'+l') := by
    simpa only [add_right_comm k' l' (-k'),add_neg_cancel,zero_add] using
      gap_shift (k+l) (k'+l') (-k')
  have hw' : Thin (3*t) w := by
    change height w ≤ _
    change height l' ≤ t at hl'
    linarith [change_g w l']
  have he : t ≤ 3*t := by linarith
  have hr' : r ≤ 1 := hv.ge.trans (s_range _)
  have h₀ := mul_le_of_le_one_left (abs_nonneg (s w.2-s l'.2)) hr'
  have ha := gap_s w l'
  rcases matching hr (by positivity : 0 ≤ 3*t) (by linarith) (hk.trans he)
    (hl.trans he) hu hv (hk'.trans he) hw' (by unfold w;abel) with hh|hh
  · exact Or.inl (by linarith only [hh,ht,ha,h₀,hw,hp,
      mul_le_mul_of_nonneg_left (abs_sub_le (s l.2) (s w.2) (s l'.2)) hr.le])
  exact Or.inr (by linarith only [hh,ht,ha,h₀,hw,hp,
    mul_le_mul_of_nonneg_left (abs_sub_le (s k.2) (s w.2) (s l'.2)) hr.le])

omit [NeZero L] in
theorem Match.max_sine (hh : Match r t k l k' l') (hr : 0 < r)
    (hu : |s k.2| ≤ r/4) (hv : |s l.2| = r) (ht : t ≤ r^2) :
    |s k'.2| ≤ 2*r ∧ |s l'.2| ≤ 2*r := by
  have he {x y : ℝ} (hx : |x| ≤ r) (hy : r*|x-y| ≤ r^2) : |y| ≤ 2*r := by
    have hh : |x-y| ≤ r := by
      apply le_of_mul_le_mul_left _ hr
      linarith only [hy]
    linarith only [hx,hh,abs_sub_abs_le_abs_sub y x,abs_sub_comm x y]
  have ha {x y : ℝ} (ha : 0 ≤ x) (hb : 0 ≤ y) (hc : r*(x+y) ≤ t) :
      r*x ≤ r^2 ∧ r*y ≤ r^2 := by
    rw [mul_add] at hc
    constructor <;> linarith only [ht,hc,mul_nonneg hr.le ha,mul_nonneg hr.le hb]
  rcases hh with h|h
  · obtain ⟨h₁,h₂⟩ := ha (abs_nonneg _) (abs_nonneg _) h
    exact ⟨he (by linarith : |s k.2| ≤ r) h₁,he hv.le h₂⟩
  obtain ⟨h₁,h₂⟩ := ha (abs_nonneg _) (abs_nonneg _) h
  exact ⟨he hv.le h₂,he (by linarith : |s k.2| ≤ r) h₁⟩

end Across
end Moat
