module

public import Moat.Counting

/-! # Stable reconstruction at fixed total momentum on the reciprocal grid
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Chords

variable {L : ℕ} [NeZero L]

def c (x : ZMod L) := cos (angle x)
def s (x : ZMod L) := sin (angle x)
def a (x : ZMod L) := (1+c x)/2
def mean (x y : ZMod L) := (c x + c y)/2
def width (x y : ZMod L) := (c x - c y)/2

omit [NeZero L] in
theorem c_range (x : ZMod L) : |c x| ≤ 1 := abs_cos_le_one _
omit [NeZero L] in
theorem s_range (x : ZMod L) : |s x| ≤ 1 := abs_sin_le_one _
omit [NeZero L] in
theorem cs (x : ZMod L) : s x ^ 2 + c x ^ 2 = 1 := sin_sq_add_cos_sq _

theorem trig_sum (x y : ZMod L) : c (x+y) = c x*c y - s x*s y ∧
    s (x+y) = c x*s y+s x*c y := by
  have h (k : ZMod L) :
      (ZMod.stdAddChar k : ℂ) = (c k : ℂ) + (s k : ℂ)*Complex.I := by
    rw [ZMod.stdAddChar_apply,ZMod.toCircle_eq_circleExp,Circle.coe_exp]
    simp only [c,s,angle,Complex.ofReal_cos,Complex.ofReal_sin,Complex.ofReal_mul,
      Complex.ofReal_ofNat,Complex.ofReal_div,Complex.ofReal_natCast]
    rw [Complex.exp_mul_I]
  have ha := AddChar.map_add_eq_mul (ZMod.stdAddChar (N := L)) x y
  rw [h,h,h] at ha
  exact ⟨by simpa using congrArg Complex.re ha,by simpa using congrArg Complex.im ha⟩

theorem c_sum (x y : ZMod L) : c (x+y) = c x*c y - s x*s y := (trig_sum x y).1

omit [NeZero L] in
theorem a_range (x : ZMod L) : 0 ≤ a x ∧ a x ≤ 1 := by
  unfold a
  constructor <;> linarith [(abs_le.mp (c_range x)).1,(abs_le.mp (c_range x)).2]

omit [NeZero L] in
theorem mean_bound (x y : ZMod L) : |mean x y| ≤ 1 := by
  have hx := abs_le.mp (c_range x)
  have hy := abs_le.mp (c_range y)
  unfold mean
  rw [abs_le]
  constructor <;> linarith

omit [NeZero L] in
theorem norm_mean (x y : ZMod L) :
    mean x y ^ 2 + ((s x+s y)/2)^2 ≤ 1 := by
  unfold mean
  linarith only [cs x,cs y,sq_nonneg (c x-c y),sq_nonneg (s x-s y)]

theorem sine_width (x y : ZMod L) :
    a (x+y)*width x y^2 = (1-a (x+y))*(a (x+y)-mean x y^2) := by
  unfold a mean width
  rw [c_sum]
  linear_combination (s y ^ 2 / 4) * cs x + ((1-c x^2)/4) * cs y

theorem sine_product (x y : ZMod L) :
    a (x+y)*(s x*s y) = mean x y^2 - a (x+y)^2 := by
  unfold a mean
  rw [c_sum]
  linear_combination -(s y ^ 2 / 4) * cs x - ((1-c x^2)/4) * cs y

theorem half_mean (x y : ZMod L) : mean x y ^ 2 ≤ a (x+y) := by
  unfold mean a
  rw [c_sum]
  linarith only [cs x,cs y,sq_nonneg (s x-s y)]

theorem half_sign (x y : ZMod L) : ((s x+s y)/2)^2 ≤ 1 - a (x+y) := by
  unfold a
  rw [c_sum]
  linarith only [cs x,cs y,sq_nonneg (c x-c y)]

theorem sign_sum (x y : ZMod L) :
    a (x+y) * (s x + s y) = mean x y * s (x+y) := by
  unfold a mean
  rw [c_sum,(trig_sum x y).2]
  linear_combination -(s y/2) * cs x - (s x/2) * cs y

def slope (x y x' y' : ZMod L) :=
  (1-a (x+y)) * (mean x y + mean x' y') / a (x+y)

theorem width_eq {x y x' y' : ZMod L} (h : x+y = x'+y') (ha : 0 < a (x+y)) :
    width x' y' ^ 2 - width x y ^ 2 = slope x y x' y' * (mean x y - mean x' y') := by
  have he := sine_width x' y'
  rw [← h] at he
  rw [slope,div_mul_eq_mul_div,eq_div_iff ha.ne']
  linear_combination he - sine_width x y

theorem product_eq {x y x' y' : ZMod L} (h : x+y = x'+y') :
    a (x+y) * (s x*s y - s x'*s y') =
      (mean x y + mean x' y') * (mean x y - mean x' y') := by
  have he := sine_product x' y'
  rw [← h] at he
  linear_combination sine_product x y - he

def Thin (t : ℝ) (k : Site L) := |g (momentum k)| ≤ t

omit [NeZero L] in
theorem Thin.equation {t : ℝ} {k : Site L} (h : Thin t k) :
    |c k.1 + c k.2 - 1| ≤ t := h

omit [NeZero L] in
theorem mean_near {t : ℝ} {k l : Site L} (hk : Thin t k) (hl : Thin t l) :
    |mean k.1 l.1 + mean k.2 l.2 - 1| ≤ t := by
  have hk' := abs_le.mp hk.equation
  have hl' := abs_le.mp hl.equation
  rw [abs_le]
  unfold mean
  constructor <;> linarith

omit [NeZero L] in
theorem width_near {t : ℝ} {k l : Site L} (hk : Thin t k) (hl : Thin t l) :
    |width k.1 l.1 ^ 2 - width k.2 l.2 ^ 2| ≤ 2*t := by
  have hk' := abs_le.mp hk.equation
  have hl' := abs_le.mp hl.equation
  have he : |width k.1 l.1 + width k.2 l.2| ≤ t := by
    rw [abs_le]; unfold width;constructor <;> linarith
  have hh : |width k.1 l.1 - width k.2 l.2| ≤ 2 := by
    rw [abs_le]
    unfold width
    have h₁ := abs_le.mp (c_range k.1)
    have h₂ := abs_le.mp (c_range k.2)
    have h₃ := abs_le.mp (c_range l.1)
    have h₄ := abs_le.mp (c_range l.2)
    constructor <;> linarith
  rw [sq_sub_sq,abs_mul,mul_comm]
  exact mul_le_mul hh he (abs_nonneg _) (by norm_num)

end Chords
end Moat
