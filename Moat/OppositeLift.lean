module

public import Moat.OppositeNear

/-! # A bounded total-momentum multiplier on opposite annuli
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Opposite
open Moat.Chords Moat.Across Moat.Aperture
variable {L : ℕ} [NeZero L] {k l P Q : Site L} {d r t h u v x y z : ℝ}


def pair (d y x : ℝ) := shade d (y/2-x) * shade d (y/2+x)

def denom (r y : ℝ) := max |y| (r/4)

def lift (d r : ℝ) (P : Site L) :=
  pair d (s P.2) (s P.1 / denom r (s P.2))

theorem pair_flip (d y x : ℝ) : pair d y (-x) = pair d y x := by
  rw [pair,pair,sub_neg_eq_add,←sub_eq_add_neg,mul_comm]

theorem pair_eq (hr : r ≤ 4*|y|) (hσ : z = 1 ∨ z = -1) (x : ℝ) (d : ℝ) :
    pair d y (x / denom r y) =
       shade d (y/2-x/y*z) * shade d (y/2+x/y*z) := by
  change _ = pair d y (x/y*z)
  rw [denom,max_eq_left (by linarith : r/4 ≤ |y|)]
  rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg hy]
    rcases hσ with rfl|rfl <;> simp only [mul_one,mul_neg,pair_flip]
  rw [abs_of_nonpos hy,div_neg,pair_flip]
  rcases hσ with rfl|rfl <;> simp only [mul_one,mul_neg,pair_flip]

theorem product_delta {a b c e : ℝ} (ha : |a| ≤ 1) (he : |e| ≤ 1) :
    |a*b-c*e| ≤ |a-c|+|b-e| := by
  rw [show a*b-c*e=(a-c)*e+a*(b-e) by ring]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) he
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) ha

theorem shade_abs (d x : ℝ) : |shade d x| ≤ 1 :=
  (abs_of_nonneg (shade_range d x).1).trans_le (shade_range d x).2

theorem compare (hd : 0 < d) (x y u v : ℝ) :
    d * |shade d x * shade d y - shade d u * shade d v| ≤ |x-u|+|y-v| := by
  have he := (product_delta (shade_abs d x) (shade_abs d v)).trans
    (add_le_add (shade_step hd x u) (shade_step hd y v))
  rw [←add_div,le_div_iff₀ hd,mul_comm] at he
  exact he

theorem pair_active (hd : 0 < d) (h : pair d y x ≠ 0) :
    |x| ≤ 2*d ∧ |y| ≤ 4*d := by
  have ha : |y/2-x| < 2*d := not_le.mp fun he => left_ne_zero_of_mul h (shade_off hd he)
  have hb : |y/2+x| < 2*d := not_le.mp fun he => right_ne_zero_of_mul h (shade_off hd he)
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith only [abs_lt.mp ha,abs_lt.mp hb]

omit [NeZero L] in
theorem lift_range (d r : ℝ) (P : Site L) : 0 ≤ lift d r P ∧ lift d r P ≤ 1 :=
  ⟨mul_nonneg (shade_range ..).1 (shade_range ..).1,
   (mul_le_of_le_one_right (shade_range ..).1 (shade_range ..).2).trans (shade_range ..).2⟩

theorem denom_pos (hr : 0 < r) (y : ℝ) : 0 < denom r y :=
  lt_of_lt_of_le (by positivity : 0 < r/4) (le_max_right ..)

omit [NeZero L] in
theorem narrow_of_lift (hd : radii d r) (hr : RingAt r P) (he : lift d r P ≠ 0) :
    narrow d r P := by
  have hx := (pair_active hd.1 he).1
  rw [abs_div,abs_of_pos (denom_pos hd.2.2.1 _),div_le_iff₀ (denom_pos hd.2.2.1 _)] at hx
  have hh : denom r (s P.2) ≤ 100*r := max_le hr.upper.2 (by linarith [hd.2.2.1])
  unfold narrow
  linarith only [hx,mul_le_mul_of_nonneg_left hh hd.1.le,mul_pos hd.1 hd.2.2.1]

theorem recover (hd : radii d r) (hr : RingAt r P)
    (hk : Thin t k) (hl : Thin t l) (hp : k+l=P) (ht : t ≤ d*r) :
    d*r*|near d k * near d l - lift d r P| ≤ 16*t+10^27*d^4 := by
  have ht₀ : 0 ≤ t := (abs_nonneg _).trans hk
  by_cases hn : narrow d r P
  · obtain ⟨σ,hσ,h⟩ := reconstruct hd hr hn (by linarith only [ht,ht₀]) hk hl hp
    rw [lift,pair_eq (hn.lower hd hr) hσ,near,near]
    rw [le_div_iff₀ hd.2.2.1] at h
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right (compare hd.1 ..) hd.2.2.1.le).trans h
  have hu := not_ne_iff.mp (fun he => hn (narrow_of_lift hd hr he))
  have he : 2*d ≤ |s k.2| := le_of_not_ge fun hh => hn (from_near hd hr ht hk hl hp hh)
  rw [hu,near,shade_off hd.1 he,zero_mul,sub_zero,abs_zero,mul_zero]
  positivity

theorem ratio_move (hd : 0 < d) (hr : 0 < r)
    (ha : |x/denom r y| ≤ 2*d) (u v : ℝ) :
    r*|x/denom r y-u/denom r v| ≤ 4*(|x-u|+2*d*|y-v|) := by
  have hp := denom_pos hr y
  have hq := denom_pos hr v
  have h : |denom r v-denom r y| ≤ |y-v| :=
    ((abs_max_sub_max_le_abs _ _ _).trans (abs_abs_sub_abs_le_abs_sub _ _)).trans_eq
      (abs_sub_comm ..)
  have he : denom r v*(x/denom r y-u/denom r v) =
      x-u+x/denom r y*(denom r v-denom r y) := by field_simp;ring
  have hh : r ≤ 4*denom r v := by unfold denom;linarith only [le_max_right |v| (r/4)]
  refine (mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans ?_
  rw [mul_assoc,←abs_of_pos hq,←abs_mul,abs_of_pos hq,he]
  refine mul_le_mul_of_nonneg_left ((abs_add_le ..).trans (add_le_add le_rfl ?_)) (by norm_num)
  rw [abs_mul]
  exact mul_le_mul ha h (abs_nonneg _) (by positivity)

omit [NeZero L] in
theorem drift_of_active (hd : radii d r) (he : lift d r P ≠ 0) (Q : Site L) :
    d*r*|lift d r P-lift d r Q| ≤
      8*|s P.1-s Q.1| + 116*d*|s P.2-s Q.2| := by
  have hz := ratio_move hd.1 hd.2.2.1 (pair_active hd.1 he).1 (s Q.1) (s Q.2)
  let a := s P.1/denom r (s P.2)
  let b := s Q.1/denom r (s Q.2)
  have ht : d*|lift d r P-lift d r Q| ≤ |s P.2-s Q.2|+2*|a-b| := by
    refine (compare hd.1 (s P.2/2-a) (s P.2/2+a) (s Q.2/2-b) (s Q.2/2+b)).trans ?_
    rw [show s P.2/2-a-(s Q.2/2-b)=(s P.2-s Q.2)/2-(a-b) by ring,
      show s P.2/2+a-(s Q.2/2+b)=(s P.2-s Q.2)/2+(a-b) by ring]
    refine ((add_le_add (abs_sub ..) (abs_add_le ..))).trans ?_
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  unfold a b at ht
  linarith only [mul_le_mul_of_nonneg_left ht hd.2.2.1.le,hz,
    mul_le_mul_of_nonneg_right hd.2.2.2 (abs_nonneg (s P.2-s Q.2))]

omit [NeZero L] in
theorem drift (hd : radii d r) (P Q : Site L) :
    d*r*|lift d r P-lift d r Q| ≤
      8*|s P.1-s Q.1| + 116*d*|s P.2-s Q.2| := by
  by_cases hp : lift d r P = 0
  · by_cases hq : lift d r Q = 0
    · have := hd.1
      rw [hp,hq,sub_zero,abs_zero,mul_zero]
      positivity
    rw [abs_sub_comm,abs_sub_comm (s P.1),abs_sub_comm (s P.2)]
    exact drift_of_active hd hq _
  exact drift_of_active hd hp _

end Opposite
end Moat
