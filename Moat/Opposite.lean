module

public import Moat.ApertureCorners

/-! # Tangential reconstruction for opposite tips from the exact difference of the two symbols
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Opposite
open Moat.Chords Moat.Across Moat.Aperture
variable {L : ℕ} [NeZero L] {k l P Q : Site L} {d r t h u v x y z : ℝ}


def RingAt (r : ℝ) (P : Site L) := r ≤ gap P 0 ∧ gap P 0 ≤ 100*r

def radii (d r : ℝ) := 0 < d ∧ d ≤ 1/1000000000000 ∧ 0 < r ∧ r ≤ 100*d

theorem radii.small (h : radii d r) : r ≤ 1/10000000000 :=
  by linarith [h.2.1,h.2.2.2]

theorem radii.tiny (h : radii d r) : 100*r ≤ 1/10000 := by linarith [h.small]

omit [NeZero L] in
theorem base_step (p : ZMod L) : stepDist p 0 = (1-c p) + |s p| := by
  rw [stepDist,show c (0:ZMod L) = 1 by simp [c,angle],show s (0:ZMod L) = 0 by simp [s,angle],
    sub_zero,abs_of_nonpos (sub_nonpos.mpr (abs_le.mp (c_range p)).2)]
  ring

omit [NeZero L] in
theorem loss (p : ZMod L) (h : stepDist p 0 ≤ 1) :
    0 ≤ 1-c p ∧ 1-c p ≤ |s p|^2 ∧ stepDist p 0 ≤ 2*|s p| := by
  rw [base_step] at h ⊢
  have hn := sub_nonneg.mpr (abs_le.mp (c_range p)).2
  have hc : 0 ≤ c p := by linarith [abs_nonneg (s p)]
  have hs : 1-c p ≤ |s p|^2 := by
    rw [sq_abs]
    linarith only [cs p,mul_nonneg hc hn]
  exact ⟨hn,hs,by linarith [show |s p|^2 ≤ |s p| by rw [sq];exact mul_le_of_le_one_right (abs_nonneg _) (s_range p)]⟩

omit [NeZero L] in
theorem sine_bound (p : ZMod L) : |s p| ≤ stepDist p 0 := by
  rw [base_step]
  exact le_add_of_nonneg_left (sub_nonneg.mpr (abs_le.mp (c_range p)).2)

omit [NeZero L] in
theorem RingAt.upper (h : RingAt r P) : |s P.1| ≤ 100*r ∧ |s P.2| ≤ 100*r :=
  ⟨(sine_bound _).trans ((le_add_of_nonneg_right (step_nonneg ..)).trans h.2),
    (sine_bound _).trans ((le_add_of_nonneg_left (step_nonneg ..)).trans h.2)⟩

omit [NeZero L] in
theorem RingAt.losses (h : RingAt r P) (h' : 100*r ≤ 1) :
    1-c P.1 ≤ |s P.1|^2 ∧ 1-c P.2 ≤ |s P.2|^2 ∧
    r ≤ 2*|s P.1| + 2*|s P.2| := by
  have hx := loss P.1 ((le_add_of_nonneg_right (step_nonneg ..)).trans (h.2.trans h'))
  have hy := loss P.2 ((le_add_of_nonneg_left (step_nonneg ..)).trans (h.2.trans h'))
  exact ⟨hx.2.1,hy.2.1,h.1.trans (add_le_add hx.2.2 hy.2.2)⟩

theorem decode (a b : ZMod L) :
    c b = c (a+b)*c a + s (a+b)*s a ∧ s b = s (a+b)*c a - c (a+b)*s a := by
  rw [c_sum,(trig_sum a b).2]
  constructor
  · linear_combination -c b * cs a
  · linear_combination -s b * cs a

theorem symbol_diff (hk : Thin t k) (hl : Thin t l) (hp : k+l=P) :
    |s P.1 * s k.1 + s P.2 * s k.2 -
      ((1-c P.1)*c k.1 + (1-c P.2)*c k.2)| ≤ 2*t := by
  have ha := abs_le.mp hl.equation
  rw [(decode k.1 l.1).1,(decode k.2 l.2).1,show k.1+l.1=P.1 from congrArg Prod.fst hp,
    show k.2+l.2=P.2 from congrArg Prod.snd hp] at ha
  rw [abs_le]
  constructor <;> linarith only [ha,abs_le.mp hk.equation]

omit [NeZero L] in
theorem abs_factor (p : ZMod L) (x : ℝ) : |x * c p| ≤ |x| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (c_range _)

theorem small_dot (hk : Thin t k) (hl : Thin t l) (hp : k+l=P)
    (hr : RingAt r P) (hr' : 100*r ≤ 1) :
    |s P.1 * s k.1 + s P.2 * s k.2| ≤ 2*t + 20000*r^2 := by
  have hh := hr.losses hr'
  have hx : |(1-c P.1)*c k.1| ≤ (100*r)^2 := by
    refine (abs_factor ..).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr (abs_le.mp (c_range _)).2)]
    exact hh.1.trans (pow_le_pow_left₀ (abs_nonneg _) hr.upper.1 _)
  have hy : |(1-c P.2)*c k.2| ≤ (100*r)^2 := by
    refine (abs_factor ..).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr (abs_le.mp (c_range _)).2)]
    exact hh.2.1.trans (pow_le_pow_left₀ (abs_nonneg _) hr.upper.2 _)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hx,abs_le.mp hy,abs_le.mp (symbol_diff hk hl hp)]

def narrow (d r : ℝ) (P : Site L) := |s P.1| ≤ 5000000*d*r

omit [NeZero L] in
theorem narrow.lower (hd : radii d r) (hr : RingAt r P) (hu : narrow d r P) :
    r ≤ 4*|s P.2| := by
  unfold narrow at hu
  linarith only [(hr.losses (by linarith [hd.tiny])).2.2,hu,
    mul_le_mul_of_nonneg_right hd.2.1 hd.2.2.1.le,hd.2.2.1]

theorem from_near (hd : radii d r) (hr : RingAt r P) (ht : t ≤ d*r)
    (hk : Thin t k) (hl : Thin t l) (hp : k+l=P) (he : |s k.2| ≤ 2*d) :
    narrow d r P := by
  have hs := (thin_tip hd.1 (by linarith [hd.2.1])
    (ht.trans (mul_le_of_le_one_right hd.1.le (by linarith [hd.small]))) hk he).2.2
  have hx : |s P.1| ≤ 2*|s P.1*s k.1| := by
    rw [abs_mul]
    linarith only [mul_le_mul_of_nonneg_left (by linarith [hd.2.1] : 1/2 ≤ |s k.1|) (abs_nonneg (s P.1))]
  have hy : |s P.2*s k.2| ≤ 100*r*(2*d) := by
    rw [abs_mul]
    exact mul_le_mul hr.upper.2 he (abs_nonneg _) (by linarith [hd.2.2.1])
  have ha : |s P.1*s k.1| ≤ 2*t+20000*r^2 + 100*r*(2*d) := by
    simpa only [add_sub_cancel_right] using (abs_sub _ (s P.2*s k.2)).trans (add_le_add
      (small_dot hk hl hp hr (by linarith [hd.tiny])) hy)
  unfold narrow
  linarith only [ht,hx,ha,mul_le_mul_of_nonneg_right hd.2.2.2 hd.2.2.1.le,
    mul_pos hd.1 hd.2.2.1]

theorem localize (hd : radii d r) (hr : RingAt r P) (hu : narrow d r P)
    (hk : Thin t k) (hl : Thin t l) (hp : k+l=P) :
    |s k.2| ≤ 30000000*d+8*t/r := by
  have hx : |s P.1*s k.1| ≤ 5000000*d*r := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (s_range _)).trans hu
  have hy : |s P.2*s k.2| ≤ 2*t+20000*r^2+5000000*d*r := by
    simpa only [add_sub_cancel_left] using (abs_sub _ (s P.1*s k.1)).trans (add_le_add
      (small_dot hk hl hp hr (by linarith [hd.tiny])) hx)
  rw [abs_mul] at hy
  rw [←sub_le_iff_le_add',le_div_iff₀ hd.2.2.1]
  linarith only [hy,mul_le_mul_of_nonneg_right (hu.lower hd hr) (abs_nonneg (s k.2)),
    mul_le_mul_of_nonneg_right hd.2.2.2 hd.2.2.1.le,mul_pos hd.1 hd.2.2.1]

end Opposite
end Moat
