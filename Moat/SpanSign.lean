module

public import Moat.BridgeLine
public import Moat.TrackCharge

/-! # Recovering the sign of the horizontal coordinate in a transverse unordered pair
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace SpanPair
open Moat.Chords Moat.Cloud Moat.Across Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {k l q v z : Site L}
    {Z Y : Finset (Site L)} {r d t A B : ℝ} {f g : Site L → ℝ}


open Moat.Track
variable {H : ℕ} {u : ℝ} {P i : Site L} {x y : Ix H}

open Moat.Opposite
variable {k' l' : Site L} {τ w a b : ℝ}


omit [NeZero L] in
theorem tip (ht : 100*t ≤ r^2) (hk : Thin t k) (hr : 0 < r)
    (hr' : r ≤ 1) (hu : |s k.2| ≤ r/4) :
    |c k.1| ≤ r^2/6 ∧ 9/10 ≤ |s k.1| := by
  have he : t ≤ 1/100 := by nlinarith only [ht,hr',hr]
  have hh : |c k.1| ≤ r^2/6 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hk.equation,(cos_y he hk).2.1,
      (abs_le.mp (c_range k.2)).2,pow_le_pow_left₀ (abs_nonneg _) hu 2,ht,sq_nonneg r]
  have hx : |c k.1| ≤ 1/6 := by nlinarith only [hh,hr',hr]
  refine ⟨hh,le_of_sq_le_sq ?_ (abs_nonneg _)⟩
  rw [sq_abs]
  have hh' := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hh'
  linarith only [hh',cs k.1]

theorem separate (ht : 100*t ≤ r^2) (hk : Thin t k) (hl : Thin t l)
    (hr : 0 < r) (hu : |s k.2| ≤ r/4) (hv : |s l.2| = r) :
    r^2/4 ≤ |s (k.1+l.1)| := by
  have hr' : r ≤ 1 := hv.ge.trans (s_range _)
  have hi := tip ht hk hr hr' hu
  have hm := (cos_y (by nlinarith only [ht,hr',hr] : t ≤ 1/100) hl).2.2
  rw [hv] at hm
  have h₁ : 49/100*r^2 ≤ |c l.1| :=
    (show 49/100*r^2 ≤ c l.1 by linarith only [hm,ht,(abs_le.mp hl.equation).1]).trans (le_abs_self _)
  have h₂ := mul_le_mul hi.2 h₁ (by positivity) (abs_nonneg _)
  have h₃ : |c k.1*s l.1| ≤ r^2/6 := by
    rw [abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) (s_range _)).trans hi.1
  rw [←abs_mul] at h₂
  have he : |s k.1*c l.1| ≤ |s (k.1+l.1)| + |c k.1*s l.1| := by
    rw [(trig_sum _ _).2]
    simpa using abs_sub (c k.1*s l.1+s k.1*c l.1) (c k.1*s l.1)
  linarith only [h₂,h₃,he,sq_nonneg r]

omit [NeZero L] in
theorem unit_move {x y : ZMod L} {a : ℝ} (hs : 3/4 ≤ |s x|)
    (hm : |s x-s y| ≤ 1/2) (hc : |c x-c y| ≤ a) :
    |s x-s y| ≤ 2*a := by
  have he : 1 ≤ |s x+s y| := by
    have hh := abs_add_le (s x+s y) (s x-s y)
    rw [show s x+s y+(s x-s y) = 2*s x by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
    linarith only [hh,hs,hm]
  have hh : |(s x+s y)*(s x-s y)| = |(c x+c y)*(c x-c y)| := by
    rw [←sq_sub_sq,←sq_sub_sq,abs_sub_comm (c x^2)]
    congr 1
    linarith only [cs x,cs y]
  rw [abs_mul,abs_mul] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right he (abs_nonneg (s x-s y)),
    mul_le_mul (show |c x+c y| ≤ 2 from (abs_add_le ..).trans (by linarith only [c_range x,c_range y]))
      hc (abs_nonneg _) (by norm_num)]

omit [NeZero L] in
theorem align_y (ht : 10^8*t ≤ r^2) (hk : Thin t k) (hk' : Thin t k')
    (hr : 0 < r) (hr' : r ≤ 1) (hu : |s k.2| ≤ r/4)
    (hy : r*|s k.2-s k'.2| ≤ 35200*t) :
    |c k.2-c k'.2| ≤ 35200*t ∧ |c k.1-c k'.1| ≤ 35202*t := by
  have he : t ≤ 1/100 := by nlinarith only [ht,hr',hr]
  have hm : |s k.2-s k'.2| ≤ r/4 := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [hy,ht,sq_nonneg r]
  have hv : |s k'.2| ≤ r/2 := by
    linarith only [hm,hu,abs_sub_abs_le_abs_sub (s k'.2) (s k.2),abs_sub_comm (s k'.2) (s k.2)]
  have hb : 1 ≤ |c k.2+c k'.2| := by
    refine le_trans ?_ (le_abs_self _)
    linarith only [(cos_y he hk).2.1,(cos_y he hk').2.1,
      pow_le_pow_left₀ (abs_nonneg _) hu 2,pow_le_pow_left₀ (abs_nonneg _) hv 2,
      pow_le_pow_left₀ hr.le hr' 2]
  have hh : |(s k.2+s k'.2)*(s k.2-s k'.2)| = |(c k.2+c k'.2)*(c k.2-c k'.2)| := by
    rw [←sq_sub_sq,←sq_sub_sq,abs_sub_comm (c k.2^2)]
    congr 1
    linarith only [cs k.2,cs k'.2]
  rw [abs_mul,abs_mul] at hh
  have h₁ : |c k.2-c k'.2| ≤ 35200*t := by
    refine (le_mul_of_one_le_left (abs_nonneg _) hb).trans (hh.ge.trans ?_)
    exact (mul_le_mul_of_nonneg_right ((abs_add_le ..).trans (by linarith only [hu,hv,hr] :
      |s k.2|+|s k'.2| ≤ r)) (abs_nonneg _)).trans hy
  refine ⟨h₁,abs_le.mpr ?_⟩
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp hk.equation,abs_le.mp hk'.equation]

end SpanPair
end Moat
