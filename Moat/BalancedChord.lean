module

public import Moat.Mask

/-! # Recover squared relative displacements uniformly up to the axis caps
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Chords

variable {L : ℕ} [NeZero L]

variable {t δ σ : ℝ} {k l k' l' : Site L}

omit [NeZero L] in
theorem balance {α β m n : ℝ} (ha : 0 < α) (hb : 0 ≤ β)
    (hc : α ≤ 32 ∨ β ≤ 32) (ht : 0 ≤ t)
    (h₀ : |m+n| ≤ 2*t) (h₁ : |α*m-β*n| ≤ 4*t) :
    |α*m| ≤ 68*t := by
  have hp := add_pos_of_pos_of_nonneg ha hb
  have he : α*β ≤ 32*(α+β) := by
    rcases hc with h|h
    · nlinarith
    · nlinarith
  apply le_of_mul_le_mul_left _ hp
  rw [←abs_of_pos hp,←abs_mul,abs_of_pos hp,
    show (α+β)*(α*m) = α*(α*m-β*n) + (α*β)*(m+n) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos ha,abs_of_nonneg (mul_nonneg ha.le hb)]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ ha.le)
    (mul_le_mul he h₀ (abs_nonneg _) (by positivity))).trans ?_
  nlinarith only [hb,ht]

omit [NeZero L] in
theorem Interior.high (hδ : 0 < δ) (hσ : σ^2 = 1) (h : Interior δ σ k) :
    √δ ≤ σ*s k.1 := by
  rw [sqrt_le_iff,mul_pow,hσ,one_mul]
  refine ⟨hδ.le.trans h.2.2,?_⟩
  nlinarith only [cs k.1,h.2.1,h.1,hδ,(abs_le.mp (c_range k.1)).2,
    mul_nonneg (hδ.le.trans h.1) (sub_nonneg.mpr (abs_le.mp (c_range k.1)).2)]

omit [NeZero L] in
theorem Interior.product (hδ : 0 < δ) (hσ : σ^2 = 1)
    (hi : Interior δ σ k) (hj : Interior δ σ l) :
    δ ≤ s k.1 * s l.1 := by
  have h := mul_le_mul (hi.high hδ hσ) (hj.high hδ hσ) (sqrt_nonneg _)
    (hδ.le.trans hi.2.2)
  rwa [mul_self_sqrt hδ.le,mul_mul_mul_comm,←sq σ,hσ,one_mul] at h

theorem Interior.gap (hδ : 0 < δ) (hσ : σ^2 = 1)
    (hi : Interior δ σ k) (hj : Interior δ σ l) :
    δ ≤ 1-a (k.1+l.1) := by
  have he : √δ ≤ σ*((s k.1+s l.1)/2) := by linarith [hi.high hδ hσ,hj.high hδ hσ]
  have hh := pow_le_pow_left₀ (sqrt_nonneg _) he 2
  rw [mul_pow,hσ,one_mul,sq_sqrt hδ.le] at hh
  exact hh.trans (half_sign ..)

theorem slope_strong (hδ : 0 < δ) (hσ : σ^2 = 1)
    (hi : Interior δ σ k) (hj : Interior δ σ l) (h : -(δ/2) ≤ mean k'.1 l'.1) :
    δ/2 ≤ slope k.1 l.1 k'.1 l'.1 := by
  have ha := (a_range (k.1+l.1)).1
  have he := (hi.main hj).1
  have hp : 0 < a (k.1+l.1) := (by positivity : 0 < δ^2).trans_le
    ((pow_le_pow_left₀ hδ.le he 2).trans (half_mean ..))
  have hh : a (k.1+l.1) ≤ mean k.1 l.1 := by
    apply le_of_sq_le_sq _ (hδ.le.trans he)
    linarith only [sine_product k.1 l.1,mul_nonneg ha
      (hδ.le.trans (Interior.product hδ hσ hi hj))]
  rw [slope,le_div_iff₀ hp]
  have hf : a (k.1+l.1)/2 ≤ mean k.1 l.1 + mean k'.1 l'.1 := by linarith
  exact (show δ/2 * a (k.1+l.1) = δ*(a (k.1+l.1)/2) by ring).trans_le
    (mul_le_mul (Interior.gap hδ hσ hi hj) hf (by positivity)
      (sub_nonneg.mpr (a_range _).2))

theorem slope_cap {x y : ZMod L} (u v : ZMod L)
    (hm : 1/4 ≤ mean x y) : slope x y u v ≤ 32 := by
  have ha := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) hm 2).trans (half_mean ..)
  rw [slope,div_le_iff₀ (by linarith : 0 < a (x+y))]
  have he : mean x y + mean u v ≤ 2 := by
    linarith [(abs_le.mp (mean_bound x y)).2,(abs_le.mp (mean_bound u v)).2]
  linarith only [ha,mul_le_mul_of_nonneg_left he (sub_nonneg.mpr (a_range (x+y)).2)]

theorem balanced_recovery (hd : 0 < δ) (_hd' : δ ≤ 1) (hσ : σ^2 = 1)
    (ht : 0 ≤ t) (ht' : t ≤ δ/2) (hi : Interior δ σ k) (hj : Interior δ σ l)
    (hk : Thin t k) (hl : Thin t l) (hk' : Thin t k') (hl' : Thin t l') (hp : k+l = k'+l') :
    |mean k.1 l.1 - mean k'.1 l'.1| ≤ 136*t/δ ∧
    |width k.1 l.1 ^ 2 - width k'.1 l'.1 ^ 2| ≤ 68*t := by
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
  have ha := slope_strong hd hσ hi hj (show -(δ/2) ≤ mean k'.1 l'.1 by linarith [h₂.1])
  have hb := slope_nonneg (show 0 ≤ mean k.2 l.2 + mean k'.2 l'.2 by linarith [h₂.2])
  have h₇ : slope k.1 l.1 k'.1 l'.1 ≤ 32 ∨ slope k.2 l.2 k'.2 l'.2 ≤ 32 := by
    rcases le_total (1/4) (mean k.1 l.1) with hh|hh
    · exact Or.inl (slope_cap _ _ hh)
    · exact Or.inr (slope_cap _ _ (by linarith [(abs_le.mp h₀).1]))
  have hx : 0 < slope k.1 l.1 k'.1 l'.1 := by linarith
  have hr : |slope k.1 l.1 k'.1 l'.1 * (mean k.1 l.1 - mean k'.1 l'.1)| ≤ 68*t := by
    apply balance (n := mean k.2 l.2 - mean k'.2 l'.2) hx hb h₇ ht
    · rw [abs_le] at h₀ h₁ ⊢
      constructor <;> linarith
    · rw [←ex,←ey]
      have hw := abs_le.mp (width_near hk hl)
      have hw' := abs_le.mp (width_near hk' hl')
      rw [abs_le]
      constructor <;> linarith
  refine ⟨?_,by rwa [abs_sub_comm,ex]⟩
  rw [abs_mul,abs_of_pos hx] at hr
  rw [le_div_iff₀ hd]
  linarith only [hr,mul_le_mul_of_nonneg_right ha (abs_nonneg (mean k.1 l.1 - mean k'.1 l'.1))]

theorem product_width {x y u v : ZMod L} (h : x+y = u+v) (hh : 0 < a (x+y)) :
    (1-a (x+y)) * (s x*s y - s u*s v) = width u v^2 - width x y^2 := by
  rw [width_eq h hh,slope]
  have he := product_eq h
  field_simp
  linear_combination (1-a (x+y))*he

theorem balanced_sign (hd : 0 < δ) (hd' : δ ≤ 1) (hσ : σ^2 = 1)
    (ht : 0 ≤ t) (ht' : 200*t ≤ δ^2) (hi : Interior δ σ k) (hj : Interior δ σ l)
    (hk : Thin t k) (hl : Thin t l) (hk' : Thin t k') (hl' : Thin t l') (hp : k+l = k'+l') :
    0 < σ*s k'.1 ∧ 0 < σ*s l'.1 := by
  have ht₀ : t ≤ δ/2 := by nlinarith
  have hh := balanced_recovery hd hd' hσ ht ht₀ hi hj hk hl hk' hl' hp
  have hm := (hi.main hj).1
  have hm' : 0 < mean k'.1 l'.1 := by
    have hu : 136*t/δ < δ := (div_lt_iff₀ hd).mpr (by nlinarith)
    linarith [(abs_le.mp hh.1).2]
  have ha := (pow_le_pow_left₀ hd.le hm 2).trans (half_mean _ _)
  have hx : k.1+l.1=k'.1+l'.1 := congrArg Prod.fst hp
  have ha' : 0 < a (k.1+l.1) := (show 0 < δ^2 by positivity).trans_le ha
  have hprod : 0 < s k'.1 * s l'.1 := by
    by_contra! hn
    have hs : δ ≤ s k.1 * s l.1 - s k'.1 * s l'.1 := by linarith [hi.product hd hσ hj]
    have he := mul_le_mul (hi.gap hd hσ hj) hs hd.le (sub_nonneg.mpr (a_range _).2)
    rw [product_width hx ha'] at he
    linarith only [he,(abs_le.mp hh.2).1,ht',show 0 < δ^2 by positivity]
  have hp' : 0 < (σ*s k'.1) * (σ*s l'.1) := by
    rw [mul_mul_mul_comm,←sq σ,hσ,one_mul]
    exact hprod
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

variable {d u v : ℝ}
open Window

theorem precise_pair_active (hδ : 0 < δ) (hδ' : δ ≤ 1) (hd : 0 < d) (hd' : d ≤ δ)
    (hσ : σ^2 = 1) (ht : 0 ≤ t) (ht' : 200*t ≤ δ^2)
    (hu : Center δ d u) (hv : Center δ d v) (h : pair σ d u v k l ≠ 0)
    (hk : Thin t k) (hl : Thin t l) (hk' : Thin t k') (hl' : Thin t l') (hp : k+l = k'+l') :
    |pair σ d u v k l - pair σ d u v k' l'| ≤ 6000*t/d^2 := by
  obtain ⟨hi,hj⟩ := pair_active hδ hd hσ hu hv h
  obtain ⟨hi',hj'⟩ := balanced_sign hδ hδ' hσ ht ht' hi hj hk hl hk' hl' hp
  have ht₀ : t ≤ δ/2 := by nlinarith
  have ht₁ := div_le_div_of_nonneg_left (show 0 ≤ 136*t by positivity) hd hd'
  obtain ⟨hm,hw⟩ := balanced_recovery hδ hδ' hσ ht ht₀ hi hj hk hl hk' hl' hp
  rw [pair_eq _ _ _ (hδ.trans_le hi.2.2) (hδ.trans_le hj.2.2),pair_eq _ _ _ hi' hj']
  refine (sym_stable hd ..).trans ((add_le_add
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hm.trans ht₁)
      (show (0:ℝ) ≤ 8 by norm_num)) hd.le)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw
      (show (0:ℝ) ≤ 66 by norm_num)) (sq_nonneg d))).trans ?_)
  field_simp
  linarith

theorem precise_pair (hδ : 0 < δ) (hδ' : δ ≤ 1) (hd : 0 < d) (hd' : d ≤ δ)
    (hσ : σ^2 = 1) (ht : 0 ≤ t) (ht' : 200*t ≤ δ^2)
    (hu : Center δ d u) (hv : Center δ d v) (hk : Thin t k) (hl : Thin t l)
    (hk' : Thin t k') (hl' : Thin t l') (hp : k+l = k'+l') :
    |pair σ d u v k l - pair σ d u v k' l'| ≤ 6000*t/d^2 := by
  by_cases h : pair σ d u v k l ≠ 0
  · exact precise_pair_active hδ hδ' hd hd' hσ ht ht' hu hv h hk hl hk' hl' hp
  by_cases h' : pair σ d u v k' l' ≠ 0
  · rw [abs_sub_comm]
    exact precise_pair_active hδ hδ' hd hd' hσ ht ht' hu hv h' hk' hl' hk hl hp.symm
  rw [not_ne_iff.mp h,not_ne_iff.mp h',sub_zero,abs_zero]
  positivity

end Chords
end Moat
