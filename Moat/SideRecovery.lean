module

public import Moat.BalancedChord

/-! # Uniform recovery in a chart oriented along an axis
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Side
open Moat.Chords Moat.Window
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {t σ d u v : ℝ}

def Face (σ : ℝ) (k : Site L) := 1/2 ≤ σ*s k.1 ∧ 1/4 ≤ c k.2
def mid (x y : ZMod L) := (s x + s y)/2
def half (x y : ZMod L) := (s x - s y)/2

theorem half_sq (x y : ZMod L) :
    half x y ^ 2 = a (x+y) - mean x y ^ 2 := by
  unfold half a mean
  rw [c_sum]
  linarith only [cs x,cs y]

theorem geometry (hσ : σ^2=1) (hi : Face σ k) (hj : Face σ l) :
    1/4 ≤ s k.1 * s l.1 ∧ 1/4 ≤ 1-a (k.1+l.1) ∧ 1/4 ≤ mean k.2 l.2 := by
  have he := mul_le_mul hi.1 hj.1 (by norm_num) (by linarith [hi.1])
  rw [mul_mul_mul_comm,←sq σ,hσ,one_mul] at he
  have hh : 1/2 ≤ σ * ((s k.1+s l.1)/2) := by linarith [hi.1,hj.1]
  have hx := pow_le_pow_left₀ (by norm_num) hh 2
  rw [mul_pow,hσ,one_mul] at hx
  unfold mean
  exact ⟨by linarith,by linarith [half_sign k.1 l.1],by linarith [hi.2,hj.2]⟩

theorem regular_slope (hσ : σ^2=1) (hi : Face σ k) (hj : Face σ l)
    (ht : 0 ≤ t) (hm : 1000*t < mean k.1 l.1) (hv : -t ≤ mean k'.1 l'.1) :
    1/8 ≤ slope k.1 l.1 k'.1 l'.1 := by
  obtain ⟨hh,hg,_⟩ := geometry hσ hi hj
  have hp : 0 < mean k.1 l.1 := by linarith
  have ha := (a_range (k.1+l.1)).1
  have hb : a (k.1+l.1) ≤ mean k.1 l.1 := by
    apply le_of_sq_le_sq _ hp.le
    linarith only [sine_product k.1 l.1,mul_nonneg ha
      (show 0 ≤ s k.1 * s l.1 by linarith)]
  have hc : 0 < a (k.1+l.1) := (pow_pos hp 2).trans_le (half_mean _ _)
  rw [Chords.slope,le_div_iff₀ hc]
  have h₀ : a (k.1+l.1)/2 ≤ mean k.1 l.1 + mean k'.1 l'.1 := by linarith
  linarith only [mul_le_mul hg h₀ (by positivity) (by linarith)]

theorem regular (hσ : σ^2=1) (hi : Face σ k) (hj : Face σ l)
    (ht : 0 ≤ t) (ht' : t ≤ 1/8) (hm : 1000*t < mean k.1 l.1)
    (hk : Thin t k) (hl : Thin t l) (hk' : Thin t k') (hl' : Thin t l')
    (hp : k+l = k'+l') :
    |mean k.1 l.1 - mean k'.1 l'.1| ≤ 544*t ∧
    |width k.1 l.1 ^ 2 - width k'.1 l'.1 ^ 2| ≤ 68*t ∧
    |mean k.2 l.2 - mean k'.2 l'.2| ≤ 546*t := by
  have h₀ := mean_near hk hl
  have h₁ := mean_near hk' hl'
  have h₂ := mean_min hk' hl'
  have h₃ := (geometry hσ hi hj).2.2
  have hx : 0 < mean k.1 l.1 := by linarith
  have hy : 0 < mean k.2 l.2 := by linarith
  have ex := width_eq (congrArg Prod.fst hp : k.1+l.1=k'.1+l'.1)
    ((pow_pos hx 2).trans_le (half_mean _ _))
  have ey := width_eq (congrArg Prod.snd hp : k.2+l.2=k'.2+l'.2)
    ((pow_pos hy 2).trans_le (half_mean _ _))
  have ha := regular_slope hσ hi hj ht hm h₂.1
  have hb := slope_nonneg (show 0 ≤ mean k.2 l.2 + mean k'.2 l'.2 by linarith [h₂.2])
  have h₇ := slope_cap k'.2 l'.2 h₃
  have h₈ : 0 < slope k.1 l.1 k'.1 l'.1 := by linarith
  have hr : |slope k.1 l.1 k'.1 l'.1 * (mean k.1 l.1 - mean k'.1 l'.1)| ≤ 68*t := by
    apply balance (n := mean k.2 l.2 - mean k'.2 l'.2) h₈ hb (.inr h₇) ht
    · rw [abs_le] at h₀ h₁ ⊢
      constructor <;> linarith
    · rw [←ex,←ey]
      have hw := abs_le.mp (width_near hk hl)
      have hw' := abs_le.mp (width_near hk' hl')
      rw [abs_le]
      constructor <;> linarith
  have hh : |mean k.1 l.1 - mean k'.1 l'.1| ≤ 544*t := by
    rw [abs_mul,abs_of_pos h₈] at hr
    linarith only [hr,mul_le_mul_of_nonneg_right ha
      (abs_nonneg (mean k.1 l.1 - mean k'.1 l'.1))]
  refine ⟨hh,by rwa [abs_sub_comm,ex],?_⟩
  rw [abs_le] at h₀ h₁ hh ⊢
  constructor <;> linarith

theorem sine_estimate {x y r w : ZMod L} (ht : 0 ≤ t)
    (hc : 1/4 ≤ mean x y) (hm : |mean x y - mean r w| ≤ 546*t)
    (he : x+y=r+w) :
    |mid x y - mid r w| ≤ 4400*t ∧ |half x y ^ 2 - half r w ^ 2| ≤ 1100*t := by
  have ha : 1/16 ≤ a (x+y) := by
    nlinarith only [hc,half_mean x y]
  constructor
  · have h : a (x+y) * (mid x y - mid r w) =
        (mean x y - mean r w) * s (x+y)/2 := by
      have h₁ := Chords.sign_sum r w
      rw [←he] at h₁
      unfold mid
      linear_combination (Chords.sign_sum x y - h₁) / 2
    have hh := congrArg abs h
    rw [abs_div,abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ a (x+y) by linarith),
      abs_of_pos (by norm_num : (0:ℝ) < 2)] at hh
    linarith only [ht,hh,mul_le_mul_of_nonneg_right ha (abs_nonneg (mid x y - mid r w)),
      mul_le_mul hm (s_range (x+y)) (abs_nonneg _) (by positivity)]
  rw [half_sq,half_sq,←he,show a (x+y)-mean x y^2-(a (x+y)-mean r w^2) =
    -(mean x y^2-mean r w^2) by ring,abs_neg,sq_sub_sq,abs_mul]
  have hh := (abs_add_le _ _).trans (add_le_add (mean_bound x y) (mean_bound r w))
  nlinarith only [ht,mul_le_mul hm hh (abs_nonneg _) (by positivity)]

theorem oriented (hσ : σ^2=1) (hi : Face σ k) (hj : Face σ l)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2000) (hm : 1000*t < mean k.1 l.1)
    (hk : Thin t k) (hl : Thin t l) (hk' : Thin t k') (hl' : Thin t l')
    (hp : k+l = k'+l') :
    0 < σ*s k'.1 ∧ 0 < σ*s l'.1 := by
  obtain ⟨h₀,h₁,_⟩ := regular hσ hi hj ht (by linarith) hm hk hl hk' hl' hp
  obtain ⟨hh,hg,_⟩ := geometry hσ hi hj
  have hx : k.1+l.1=k'.1+l'.1 := congrArg Prod.fst hp
  have hmp : 0 < mean k.1 l.1 := by linarith
  have hmp' : 0 < mean k'.1 l'.1 := by linarith [(abs_le.mp h₀).2]
  have ha := (pow_pos hmp 2).trans_le (half_mean ..)
  have hprod : 0 < s k'.1 * s l'.1 := by
    by_contra! hn
    have hs : 1/4 ≤ s k.1 * s l.1 - s k'.1 * s l'.1 := by linarith
    have he := mul_le_mul hg hs (by norm_num) (by linarith)
    rw [product_width hx ha] at he
    linarith only [he,(abs_le.mp h₁).1,ht']
  have hp' : 0 < (σ*s k'.1) * (σ*s l'.1) := by
    rw [mul_mul_mul_comm,←sq σ,hσ,one_mul]
    exact hprod
  have hy := Chords.sign_sum k'.1 l'.1
  rw [←hx] at hy
  have hs : 0 < σ * s (k.1+l.1) := by
    apply pos_of_mul_pos_right _ hmp.le
    rw [mul_left_comm,←Chords.sign_sum,mul_left_comm]
    exact mul_pos ha (by rw [mul_add];linarith [hi.1,hj.1])
  have ht₀ : 0 < σ*s k'.1 + σ*s l'.1 := by
    apply pos_of_mul_pos_right _ ha.le
    rw [←mul_add,mul_left_comm,hy,mul_left_comm]
    exact mul_pos hmp' hs
  exact (mul_pos_iff.mp hp').resolve_right (by rintro ⟨h,h'⟩;linarith)

end Side
end Moat
