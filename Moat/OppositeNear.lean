module

public import Moat.Opposite

/-! # A quantitative parabolic approximation with a fourth-order error
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Opposite
open Moat.Chords Moat.Across Moat.Aperture
variable {L : ℕ} [NeZero L] {k l P Q : Site L} {d r t h u v x y z : ℝ}


omit [NeZero L] in
theorem vertical_cos (hd : radii d r) (ht : t ≤ 100*d*r) (hk : Thin t k)
    (hy : |s k.2| ≤ 100000000*d) :
    |1-c k.2| ≤ 2*10^16*d^2 ∧ |c k.1| ≤ 3*10^16*d^2 := by
  have hx : t ≤ 10000*d^2 := by
    linarith only [ht,mul_le_mul_of_nonneg_left hd.2.2.2 hd.1.le]
  have hx' : t ≤ 1/100 := by
    linarith only [hx,pow_le_pow_left₀ hd.1.le hd.2.1 2]
  have he := (cos_y hx' hk).2.1
  have hz := pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hf := (abs_le.mp (c_range k.2)).2
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith only [he,hz,hf,abs_le.mp hk.equation,hx,sq_nonneg d]

omit [NeZero L] in
theorem signed (p : ZMod L) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ |s p-σ| ≤ |c p| := by
  have hh : 1-|s p| ≤ |c p| := by
    have hs : |s p|^2 ≤ |s p| := by
      rw [sq];exact mul_le_of_le_one_right (abs_nonneg _) (s_range p)
    have hc : |c p|^2 ≤ |c p| := by
      rw [sq];exact mul_le_of_le_one_right (abs_nonneg _) (c_range p)
    rw [sq_abs] at hs hc
    linarith only [hs,hc,cs p]
  rcases le_total 0 (s p) with he|he
  · refine ⟨1,Or.inl rfl,?_⟩
    rw [abs_of_nonneg he] at hh
    rw [abs_of_nonpos (sub_nonpos.mpr (abs_le.mp (s_range p)).2)]
    linarith
  refine ⟨-1,Or.inr rfl,?_⟩
  rw [abs_of_nonpos he] at hh
  rw [abs_of_nonneg (sub_nonneg.mpr (abs_le.mp (s_range p)).1)]
  linarith

omit [NeZero L] in
theorem quartic {s : ℝ} (hx : |x| ≤ s^2) (hz : |1-y| ≤ z) :
    |x*y - s^2/2| ≤ s^2*z + |x-s^2/2| := by
  have he : |x*(1-y)| ≤ s^2*z := by
    rw [abs_mul]
    exact mul_le_mul hx hz (abs_nonneg _) (sq_nonneg _)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp he,abs_le.mp (le_refl |x-s^2/2|)]

omit [NeZero L] in
theorem cosine_error (p : ZMod L) (h : 1-c p ≤ |s p|^2) :
    |1-c p - (s p)^2/2| ≤ |s p|^4 := by
  have hh := pow_le_pow_left₀ (sub_nonneg.mpr (abs_le.mp (c_range p)).2) h 2
  rw [←pow_mul,show (2:ℕ)*2=4 from rfl] at hh
  rw [abs_le]
  constructor <;> linarith only [hh,cs p,sq_nonneg (1-c p),show 0 ≤ |s p|^4 by positivity]

omit [NeZero L] in
theorem narrow.small_x (hd : radii d r) (hu : narrow d r P) :
    |s P.1| ≤ 5*10^8*d^2 := by
  unfold narrow at hu
  linarith only [hu,mul_le_mul_of_nonneg_left hd.2.2.2 hd.1.le]

omit [NeZero L] in
theorem RingAt.small_y (hd : radii d r) (hr : RingAt r P) :
    |s P.2| ≤ 10000*d := by
  linarith only [hr.upper.2,hd.2.2.2]

omit [NeZero L] in
theorem bend (hd : radii d r) (hr : RingAt r P) (hu : narrow d r P)
    (hy : |1-c k.2| ≤ 2*10^16*d^2) :
    |(1-c P.1)*c k.1 + (1-c P.2)*c k.2 - (s P.2)^2/2| ≤ 10^25*d^4 := by
  have hh := hr.losses (by linarith [hd.tiny])
  have hx : |(1-c P.1)*c k.1| ≤ (5*10^8*d^2)^2 := by
    refine (abs_factor ..).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr (abs_le.mp (c_range _)).2)]
    exact hh.1.trans (pow_le_pow_left₀ (abs_nonneg _) (hu.small_x hd) 2)
  have hb := hh.2.1
  have hc := cosine_error P.2 hb
  have hf : |1-c P.2| ≤ (s P.2)^2 := by
    rwa [abs_of_nonneg (sub_nonneg.mpr (abs_le.mp (c_range _)).2),←sq_abs]
  have hz := (quartic hf hy).trans (add_le_add le_rfl hc)
  have he := pow_le_pow_left₀ (abs_nonneg _) (hr.small_y hd) 2
  rw [sq_abs] at he
  rw [add_sub_assoc]
  exact (abs_add_le ..).trans ((add_le_add hx hz).trans (by
    linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg d),
      pow_le_pow_left₀ (abs_nonneg _) (hr.small_y hd) 4,show 0 ≤ d^4 by positivity]))

theorem direction (hd : radii d r) (hr : RingAt r P) (hu : narrow d r P)
    (ht : t ≤ 100*d*r) (hk : Thin t k) (hl : Thin t l) (hp : k+l=P)
    (hy : |s k.2| ≤ 100000000*d) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      |s P.2*(s k.2 - s P.2/2) + s P.1*σ| ≤ 2*t+10^26*d^4 := by
  obtain ⟨hz,hc⟩ := vertical_cos hd ht hk hy
  obtain ⟨σ,hσ,hs⟩ := signed k.1
  have hm := bend hd hr hu hz
  have he : |s P.1*(s k.1-σ)| ≤ 5*10^8*d^2*(3*10^16*d^2) := by
    rw [abs_mul]
    exact mul_le_mul (hu.small_x hd) (hs.trans hc) (abs_nonneg _) (by positivity)
  refine ⟨σ,hσ,?_⟩
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (symbol_diff hk hl hp),abs_le.mp hm,abs_le.mp he,
    show 0 ≤ d^4 by positivity]

theorem direction_sum (hd : radii d r) (hr : RingAt r P) (ht : t ≤ 100*d*r)
    (hk : Thin t k) (hp : k+l=P) (hy : |s k.2| ≤ 100000000*d) :
    |s k.2+s l.2-s P.2| ≤ 10^21*d^3 := by
  have hz := (vertical_cos hd ht hk hy).1
  have hy' := hr.small_y hd
  have he := (hr.losses (by linarith [hd.tiny])).2.1.trans
    (pow_le_pow_left₀ (abs_nonneg _) hy' 2)
  have hh : |(1-c P.2)*s k.2| ≤ (10000*d)^2*(100000000*d) := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (abs_le.mp (c_range _)).2)]
    exact mul_le_mul he hy (abs_nonneg _) (by positivity)
  have hb : |s P.2*(1-c k.2)| ≤ (10000*d)*(2*10^16*d^2) := by
    rw [abs_mul]
    exact mul_le_mul hy' hz (abs_nonneg _) (by linarith [hd.1])
  rw [(decode k.2 l.2).2,show k.2+l.2=P.2 from congrArg Prod.snd hp,abs_le]
  have := hd.1
  constructor <;> linarith only [abs_le.mp hh,abs_le.mp hb,show 0 ≤ d^3 by positivity]

theorem reconstruct (hd : radii d r) (hr : RingAt r P) (hu : narrow d r P)
    (ht : t ≤ 100*d*r) (hk : Thin t k) (hl : Thin t l) (hp : k+l=P) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      |s k.2-(s P.2/2 - s P.1/s P.2*σ)| +
      |s l.2-(s P.2/2 + s P.1/s P.2*σ)| ≤ (16*t+10^27*d^4)/r := by
  have hy : |s k.2| ≤ 100000000*d := by
    have he : t/r ≤ 100*d := (div_le_iff₀ hd.2.2.1).mpr ht
    have ha := localize hd hr hu hk hl hp
    rw [mul_div_assoc] at ha
    linarith only [he,ha,hd.1]
  obtain ⟨σ,hσ,h⟩ := direction hd hr hu ht hk hl hp hy
  have hs := direction_sum hd hr ht hk hp hy
  have h0 : s P.2 ≠ 0 := abs_pos.mp (by linarith [hu.lower hd hr,hd.2.2.1])
  have hh : r*|s k.2-(s P.2/2 - s P.1/s P.2*σ)| ≤ 4*(2*t+10^26*d^4) := by
    refine (mul_le_mul_of_nonneg_right (hu.lower hd hr) (abs_nonneg _)).trans ?_
    rw [mul_assoc,←abs_mul,show s P.2 * (s k.2-(s P.2/2 - s P.1/s P.2*σ)) =
      s P.2*(s k.2-s P.2/2)+s P.1*σ by field_simp;ring]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  have he := abs_sub (s k.2+s l.2-s P.2) (s k.2-(s P.2/2 - s P.1/s P.2*σ))
  rw [show s k.2+s l.2-s P.2-(s k.2-(s P.2/2 - s P.1/s P.2*σ)) =
    s l.2-(s P.2/2 + s P.1/s P.2*σ) by ring] at he
  refine ⟨σ,hσ,(le_div_iff₀ hd.2.2.1).mpr ?_⟩
  have := hd.1
  linarith only [mul_le_mul_of_nonneg_left (he.trans (add_le_add hs le_rfl)) hd.2.2.1.le,
    hh,mul_le_mul_of_nonneg_right hd.2.2.2 (show 0 ≤ d^3 by positivity),show 0 ≤ d^4 by positivity]

end Opposite
end Moat
