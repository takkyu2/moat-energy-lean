module

public import Moat.SideRecovery

/-! # Recovery from a nearly vanishing total momentum via relative widths
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Across
open Moat.Chords Moat.Side
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {d t r u v : ℝ}


theorem widths_aux {a b c e : ℝ} (ht : 0 ≤ t) (ht' : t ≤ r^2)
    (ha : |a+b| ≤ t) (hc : |c+e| ≤ t)
    (hb : |b| ≤ 2*r^2) (h : c^2 ≤ a^2) :
    e^2-b^2 ≤ 12*r^2*t := by
  have he : |e| ≤ |b| + 2*t := by
    have hx : |c| ≤ |a| :=
      le_of_sq_le_sq (by rwa [sq_abs,sq_abs]) (abs_nonneg _)
    have h₁ : |e| ≤ |c+e| + |c| := by simpa using abs_sub (c+e) c
    have h₂ : |a| ≤ |a+b| + |b| := by simpa using abs_sub (a+b) b
    linarith
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,add_sq,sq_abs] at h₃
  linarith only [h₃,mul_le_mul_of_nonneg_right hb ht,mul_le_mul_of_nonneg_right ht' ht]

theorem widths_rev {a b c e : ℝ} (ht : 0 ≤ t) (ha : |a+b| ≤ t) (hc : |c+e| ≤ t)
    (hb : |b| ≤ 2*r^2) (h : a^2 ≤ c^2) :
    b^2-e^2 ≤ 8*r^2*t := by
  by_cases hh : |b| ≤ |e|
  · have he := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs,sq_abs] at he
    exact (sub_nonpos.mpr he).trans (by positivity)
  have hx : |a| ≤ |c| := le_of_sq_le_sq (by rwa [sq_abs,sq_abs]) (abs_nonneg _)
  have h₁ : |b| ≤ |a+b| + |a| := by simpa using abs_sub (a+b) a
  have h₂ : |c| ≤ |c+e| + |e| := by simpa using abs_sub (c+e) e
  have he := mul_le_mul (by linarith : |b|-|e| ≤ 2*t)
    (by linarith : |b|+|e| ≤ 4*r^2) (by positivity) (by positivity)
  rw [mul_comm,←sq_sub_sq,sq_abs,sq_abs] at he
  exact he.trans_eq (by ring)

theorem mean_stability {a b c e α β x y : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ r^2) (hr : 0 < r)
    (ha : |a+b| ≤ t) (hc : |c+e| ≤ t) (hb : |b| ≤ 2*r^2)
    (hα : 0 ≤ α) (hβ : r^2/64 ≤ β) (hm : |x+y| ≤ 2*t)
    (hx : c^2-a^2 = α*x) (hy : e^2-b^2 = β*y) :
    |y| ≤ 1000*t := by
  have hp : 0 < r^2 := by positivity
  rw [abs_le] at hm ⊢
  constructor
  · by_contra! hn
    have he : a^2 ≤ c^2 := sub_nonneg.mp (hx.trans_ge (mul_nonneg hα (by linarith)))
    have hh := widths_rev ht ha hc hb he
    linarith only [hh,hy,mul_le_mul_of_nonneg_right hβ (by linarith : 0 ≤ -y),
      mul_lt_mul_of_pos_left hn hp,mul_nonneg hp.le ht]
  by_contra! hn
  have he : c^2 ≤ a^2 := sub_nonpos.mp (hx.trans_le (mul_nonpos_of_nonneg_of_nonpos hα (by linarith)))
  have hh := widths_aux ht ht' ha hc hb he
  linarith only [hh,hy,mul_le_mul_of_nonneg_right hβ (by linarith : 0 ≤ y),
    mul_lt_mul_of_pos_left hn hp,mul_nonneg hp.le ht]

omit [NeZero L] in
theorem widths (hk : Thin t k) (hl : Thin t l) :
    |width k.1 l.1+width k.2 l.2| ≤ t := by
  rw [abs_le]
  unfold width
  constructor <;> linarith only [abs_le.mp hk.equation,abs_le.mp hl.equation]

omit [NeZero L] in
theorem cos_y (ht : t ≤ 1/100) (hk : Thin t k) :
    -1/100 ≤ c k.2 ∧ 1-2*|s k.2|^2 ≤ c k.2 ∧ c k.2 ≤ 1-|s k.2|^2/2 := by
  have h : -1/100 ≤ c k.2 := by
    linarith only [ht,(abs_le.mp hk.equation).1,(abs_le.mp (c_range k.1)).2]
  rw [sq_abs]
  exact ⟨h,by nlinarith only [cs k.2,mul_nonneg (by linarith : 0 ≤ 1+2*c k.2) (sub_nonneg.mpr (abs_le.mp (c_range k.2)).2)],
    by nlinarith only [cs k.2,sq_nonneg (1-c k.2)]⟩

omit [NeZero L] in
theorem initial (ht : 0 ≤ t) (ht' : 100*t ≤ r^2)
    (hk : Thin t k) (hl : Thin t l) (hu : |s k.2| ≤ r/4) (hv : |s l.2| = r) :
    r^2/8 ≤ mean k.1 l.1 ∧ 1/4 ≤ mean k.2 l.2 ∧
    |width k.2 l.2| ≤ 2*r^2 ∧ 1-2*r^2 ≤ mean k.2 l.2 := by
  have hr : r^2 ≤ 1 := by nlinarith only [hv,s_range l.2,abs_nonneg (s l.2)]
  have he : t ≤ 1/100 := by linarith
  have ha := cos_y he hk
  have hb := cos_y he hl
  rw [hv] at hb
  have hh := pow_le_pow_left₀ (abs_nonneg _) hu 2
  have h₁ := (abs_le.mp hk.equation).1
  have h₂ := (abs_le.mp hl.equation).1
  unfold mean width
  rw [abs_le]
  refine ⟨?_,?_,⟨?_,?_⟩,?_⟩ <;> linarith [sq_nonneg |s k.2|]

theorem slope_y (hr : 0 < r) (ht : t ≤ 1/100)
    (hm : 1/4 ≤ mean k.2 l.2) (hu : |s k.2| ≤ r/4) (hv : |s l.2| = r)
    (hk' : Thin t k') (hl' : Thin t l') :
    r^2/64 ≤ slope k.2 l.2 k'.2 l'.2 := by
  have h₀ : 3*r/4 ≤ |s k.2+s l.2| := by
    have hh : |s l.2| ≤ |s k.2+s l.2| + |s k.2| := by simpa using abs_sub (s k.2+s l.2) (s k.2)
    linarith
  have hh := pow_le_pow_left₀ (by positivity) h₀ 2
  rw [sq_abs] at hh
  have he : r^2/8 ≤ 1-a (k.2+l.2) := by linarith only [hh,half_sign k.2 l.2,sq_nonneg r]
  have ha := (mean_min hk' hl').2
  have hb := pow_le_pow_left₀ (by norm_num) hm 2
  have hc : 0 < a (k.2+l.2) := by linarith only [hb,half_mean k.2 l.2]
  rw [Chords.slope,le_div_iff₀ hc]
  have hn := mul_le_mul he
    (by linarith : 1/8 ≤ mean k.2 l.2 + mean k'.2 l'.2)
    (by norm_num) (sub_nonneg.mpr (a_range _).2)
  linarith only [hn,mul_le_mul_of_nonneg_left (a_range (k.2+l.2)).2 (sq_nonneg r)]

theorem recover_mean (hr : 0 < r) (ht : 0 ≤ t) (ht' : 100*t ≤ r^2)
    (hk : Thin t k) (hl : Thin t l) (hu : |s k.2| ≤ r/4) (hv : |s l.2| = r)
    (hk' : Thin t k') (hl' : Thin t l') (hp : k+l = k'+l') :
    |mean k.2 l.2 - mean k'.2 l'.2| ≤ 1000*t := by
  obtain ⟨hx,hy,hw,_⟩ := initial ht ht' hk hl hu hv
  have ht₁ : t ≤ 1/100 := by nlinarith only [ht',hv,s_range l.2,hr]
  have ha := slope_nonneg (show 0 ≤ mean k.1 l.1 + mean k'.1 l'.1 by
    linarith only [hx,(mean_min hk' hl').1,ht,ht'])
  have hb := slope_y hr ht₁ hy hu hv hk' hl'
  have hx' : 0 < mean k.1 l.1 := by nlinarith
  have hy' : 0 < mean k.2 l.2 := by linarith
  have ex := width_eq (congrArg Prod.fst hp : k.1+l.1=k'.1+l'.1)
    ((pow_pos hx' 2).trans_le (half_mean _ _))
  have ey := width_eq (congrArg Prod.snd hp : k.2+l.2=k'.2+l'.2)
    ((pow_pos hy' 2).trans_le (half_mean _ _))
  refine mean_stability ht (by linarith) hr (widths hk hl) (widths hk' hl') hw ha hb ?_ ex ey
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (mean_near hk hl),abs_le.mp (mean_near hk' hl')]

end Across
end Moat
