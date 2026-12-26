module

public import Moat.ChordData

/-! # Quantitative two-body stability with an interior reference chord
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Chords

variable {L : ℕ} [NeZero L]

variable {t δ σ : ℝ} {k l k' l' : Site L}

def Interior (δ σ : ℝ) (k : Site L) : Prop :=
  δ ≤ c k.1 ∧ c k.1 ≤ 1-δ ∧ δ ≤ σ*s k.1

omit [NeZero L] in
theorem solve {α β m n t δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (ht : 0 ≤ t)
    (ha : δ^3/2 ≤ α) (hb : 0 ≤ β) (h₀ : |m+n| ≤ 2*t) (h₁ : |α*m-β*n| ≤ 4*t) :
    |m| ≤ 10*t/δ^3 := by
  have he : (α+β)*|m| ≤ 4*t + β*(2*t) := by
    have hx : 0 < α+β := by linarith [show 0 < δ^3/2 by positivity]
    rw [←abs_of_pos hx,←abs_mul,show (α+β)*m = α*m-β*n+β*(m+n) by ring]
    refine (abs_add_le _ _).trans (add_le_add h₁ ?_)
    rw [abs_mul,abs_of_nonneg hb]
    exact mul_le_mul_of_nonneg_left h₀ hb
  have hp : δ^3 ≤ 1 := pow_le_one₀ hd.le hd'
  by_cases hm : |m| ≤ 2*t
  · exact hm.trans ((le_div_iff₀ (by positivity)).mpr (by nlinarith only [ht,hp]))
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_nonneg hb (sub_nonneg.mpr (le_of_not_ge hm)),he,
    mul_le_mul_of_nonneg_right ha (abs_nonneg m),ht]

theorem slope_bounds {x y u v : ZMod L} (hd : 0 < δ) (hs : δ ≤ mean x y)
    (hs' : -(δ/2) ≤ mean u v) (hm : δ^2 ≤ 1-a (x+y)) :
    δ^3/2 ≤ slope x y u v ∧ slope x y u v ≤ 2/δ^2 := by
  have ha : δ^2 ≤ a (x+y) := (pow_le_pow_left₀ hd.le hs 2).trans (half_mean _ _)
  have hp : 0 < a (x+y) := (by positivity : 0 < δ^2).trans_le ha
  have hl : δ/2 ≤ mean x y + mean u v := by linarith
  have hu : mean x y + mean u v ≤ 2 := by
    linarith [(abs_le.mp (mean_bound x y)).2,(abs_le.mp (mean_bound u v)).2]
  rw [slope]
  constructor
  · rw [le_div_iff₀ hp]
    exact (mul_le_of_le_one_right (by positivity) (a_range _).2).trans
      ((show δ^3/2 = δ^2*(δ/2) by ring).trans_le
        (mul_le_mul hm hl (by positivity) ((sq_nonneg _).trans hm)))
  · refine (div_le_div_of_nonneg_right (show (1-a (x+y)) * (mean x y + mean u v) ≤ 2 by
      nlinarith [show 0 ≤ mean x y + mean u v by linarith,(a_range (x+y)).1])
      hp.le).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) ha)

omit [NeZero L] in
theorem slope_nonneg {x y u v : ZMod L} (h : 0 ≤ mean x y + mean u v) :
    0 ≤ slope x y u v := by
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr (a_range _).2) h) (a_range _).1

omit [NeZero L] in
theorem Interior.main (h : Interior δ σ k) (h' : Interior δ σ l) :
    δ ≤ mean k.1 l.1 ∧ mean k.1 l.1 ≤ 1-δ := by
  unfold mean; constructor <;> linarith [h.1,h.2.1,h'.1,h'.2.1]

theorem Interior.positive (hd : 0 < δ) (hσ : σ^2 = 1)
    (h : Interior δ σ k) (h' : Interior δ σ l) :
    δ^2 ≤ 1-a (k.1+l.1) := by
  have h₀ : δ ≤ σ*((s k.1+s l.1)/2) := by linarith [h.2.2,h'.2.2]
  have hs := pow_le_pow_left₀ hd.le h₀ 2
  rw [mul_pow,hσ,one_mul] at hs
  exact hs.trans (half_sign _ _)

omit [NeZero L] in
theorem mean_min (hk : Thin t k) (hl : Thin t l) :
    -t ≤ mean k.1 l.1 ∧ -t ≤ mean k.2 l.2 := by
  have h := (abs_le.mp (mean_near hk hl)).1
  constructor <;> linarith [(abs_le.mp (mean_bound k.1 l.1)).2,(abs_le.mp (mean_bound k.2 l.2)).2]

theorem recover_mean (hd : 0 < δ) (hd' : δ ≤ 1) (hσ : σ^2 = 1)
    (ht : 0 ≤ t) (ht' : t ≤ δ/2) (hi : Interior δ σ k) (hj : Interior δ σ l)
    (hk : Thin t k) (hl : Thin t l) (hk' : Thin t k') (hl' : Thin t l') (hp : k+l = k'+l') :
    |mean k.1 l.1 - mean k'.1 l'.1| ≤ 10*t/δ^3 ∧
    |width k.1 l.1 ^ 2 - width k'.1 l'.1 ^ 2| ≤ 20*t/δ^5 := by
  have h₀ := mean_near hk hl
  have h₁ := mean_near hk' hl'
  have h₂ := mean_min hk' hl'
  have h₃ := hi.main hj
  have h₄ : δ/2 ≤ mean k.2 l.2 := by linarith [(abs_le.mp h₀).1]
  have h₅ := (pow_le_pow_left₀ hd.le h₃.1 2).trans (half_mean _ _)
  have h₆ := (pow_le_pow_left₀ (by positivity) h₄ 2).trans (half_mean _ _)
  have ex := width_eq (congrArg Prod.fst hp : k.1+l.1=k'.1+l'.1)
    ((show 0 < δ^2 by positivity).trans_le h₅)
  have ey := width_eq (congrArg Prod.snd hp : k.2+l.2=k'.2+l'.2)
    ((show 0 < (δ/2)^2 by positivity).trans_le h₆)
  have ha := slope_bounds hd h₃.1 (show -(δ/2) ≤ mean k'.1 l'.1 by linarith [h₂.1])
    (Interior.positive hd hσ hi hj)
  have hb := slope_nonneg (show 0 ≤ mean k.2 l.2 + mean k'.2 l'.2 by linarith [h₂.2])
  have hr : |mean k.1 l.1 - mean k'.1 l'.1| ≤ 10*t/δ^3 := by
    apply solve (n := mean k.2 l.2 - mean k'.2 l'.2) hd hd' ht ha.1 hb
    · rw [abs_le] at h₀ h₁ ⊢
      constructor <;> linarith
    · rw [←ex,←ey]
      have hw := abs_le.mp (width_near hk hl)
      have hw' := abs_le.mp (width_near hk' hl')
      rw [abs_le]
      constructor <;> linarith
  refine ⟨hr,?_⟩
  rw [abs_sub_comm,ex,abs_mul,abs_of_nonneg ((show 0 ≤ δ^3/2 by positivity).trans ha.1)]
  exact (mul_le_mul ha.2 hr (abs_nonneg _) (by positivity)).trans_eq (by ring)

omit [NeZero L] in
theorem small_errors (hd : 0 < δ) (hd' : δ ≤ 1) (ht : 0 ≤ t) (ht' : 100*t ≤ δ^7) :
    t ≤ δ/2 ∧ 10*t/δ^3 < δ ∧ 20*t/δ^5 < δ^2 ∧ 10*t/δ^3 ≤ 20*t/δ^5 := by
  have h₀ : δ^7 ≤ δ^1 := pow_le_pow_of_le_one hd.le hd' (by decide)
  have h₁ : δ^7 ≤ δ^4 := pow_le_pow_of_le_one hd.le hd' (by decide)
  have h₂ : δ^5 ≤ δ^3 := pow_le_pow_of_le_one hd.le hd' (by decide)
  refine ⟨by linarith, (div_lt_iff₀ (by positivity)).mpr ?_,(div_lt_iff₀ (by positivity)).mpr ?_,?_⟩
  · linarith [show 0 < δ^7 by positivity]
  · linarith [show 0 < δ^7 by positivity]
  · exact (div_le_div_of_nonneg_right (show 10*t ≤ 20*t by linarith) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) h₂)

theorem recover_sign (hd : 0 < δ) (hd' : δ ≤ 1) (hσ : σ^2 = 1)
    (ht : 0 ≤ t) (ht' : 100*t ≤ δ^7) (hi : Interior δ σ k) (hj : Interior δ σ l)
    (hk : Thin t k) (hl : Thin t l) (hk' : Thin t k') (hl' : Thin t l') (hp : k+l = k'+l') :
    0 < σ*s k'.1 ∧ 0 < σ*s l'.1 := by
  obtain ⟨h₀,h₁,h₂,_⟩ := small_errors hd hd' ht ht'
  have he := (recover_mean hd hd' hσ ht h₀ hi hj hk hl hk' hl' hp).1
  have hm := (hi.main hj).1
  have hm' : 0 < mean k'.1 l'.1 := by linarith [(abs_le.mp he).2]
  have ha := (pow_le_pow_left₀ hd.le hm 2).trans (half_mean _ _)
  have hx : k.1+l.1=k'.1+l'.1 := congrArg Prod.fst hp
  have ha' : 0 < a (k.1+l.1) := (show 0 < δ^2 by positivity).trans_le ha
  have hh : |s k.1*s l.1 - s k'.1*s l'.1| ≤ 20*t/δ^5 := by
    rw [←mul_le_mul_iff_right₀ ha',←abs_of_pos ha',←abs_mul,product_eq hx,abs_of_pos ha',abs_mul]
    have hb : |mean k.1 l.1 + mean k'.1 l'.1| ≤ 2 :=
      (abs_add_le ..).trans (by linarith [mean_bound k.1 l.1,mean_bound k'.1 l'.1])
    refine (mul_le_mul hb he (abs_nonneg _) (by norm_num)).trans ?_
    exact (show 2*(10*t/δ^3) = δ^2*(20*t/δ^5) by field_simp;ring).trans_le
      (mul_le_mul_of_nonneg_right ha (by positivity))
  have hp₀ : δ^2 ≤ s k.1 * s l.1 := by
    rw [sq]
    exact (mul_le_mul hi.2.2 hj.2.2 hd.le (hd.trans_le hi.2.2).le).trans_eq
      (by rw [mul_mul_mul_comm,←sq σ,hσ,one_mul])
  have hp' : 0 < (σ*s k'.1) * (σ*s l'.1) := by
    rw [mul_mul_mul_comm,←sq σ,hσ,one_mul]
    linarith [(abs_le.mp hh).2]
  have hy := sign_sum k'.1 l'.1
  rw [←hx] at hy
  have hs : 0 < σ * s (k.1+l.1) := by
    apply pos_of_mul_pos_right _ (hd.trans_le hm).le
    rw [mul_left_comm,←sign_sum,mul_left_comm]
    exact mul_pos ha' (by rw [mul_add];linarith [hi.2.2,hj.2.2])
  have ht₀ : 0 < σ*s k'.1 + σ*s l'.1 := by
    apply pos_of_mul_pos_right _ ha'.le
    rw [←mul_add,mul_left_comm,hy,mul_left_comm]
    exact mul_pos hm' hs
  exact (mul_pos_iff.mp hp').resolve_right (by rintro ⟨h,h'⟩;linarith)

end Chords
end Moat
