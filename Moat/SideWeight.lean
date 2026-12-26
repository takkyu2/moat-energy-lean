module

public import Moat.SidePanel
public import Moat.ChordMetric

/-! # Separation-dependent Lipschitz bound on the symmetric product
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Side
open Moat.Chords Moat.Window
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {t σ d u v : ℝ}

omit [NeZero L] in
theorem product_step (hd : 0 < d) (a b m x y : ℝ) :
    |Window.prod d a b m x - Window.prod d a b m y| ≤ 8 * |x-y| / d := by
  have he := psi_lip hd a (m+x) (m+y)
  have hf := psi_lip hd b (m-x) (m-y)
  rw [add_sub_add_left_eq_sub] at he
  rw [sub_sub_sub_cancel_left,abs_sub_comm y x] at hf
  have hx := mul_le_mul he (psi_abs d b (m-x)) (abs_nonneg _) (by positivity)
  have hy := mul_le_mul (psi_abs d a (m+y)) hf (abs_nonneg _) (by norm_num)
  rw [←abs_mul,abs_le] at hx hy
  unfold Window.prod
  simp only [div_eq_mul_inv] at hx hy ⊢
  rw [abs_le];constructor <;> linarith only [hx,hy]

omit [NeZero L] in
theorem even_step (hd : 0 < d) (a b m x y : ℝ) :
    |sym d a b m x - sym d a b m y| ≤ 8 * abs (|x|-|y|) / d := by
  have he (x : ℝ) : sym d a b m x = sym d a b m |x| := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,sym_even]
  rw [he x,he y]
  have hh := product_step hd a b m (-|x|) (-|y|)
  rw [neg_sub_neg,abs_sub_comm |y| |x|] at hh
  unfold sym
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hh,abs_le.mp (product_step hd a b m |x| |y|)]

omit [NeZero L] in
theorem sym_separated (hd : 0 < d) (m n x y : ℝ) (ht : 0 ≤ t)
    (hs : span d u v ≤ 2) (hs' : span d u v ≤ 5*d + 2*|x|)
    (hm : |m-n| ≤ 4400*t) (hw : |x^2-y^2| ≤ 1100*t) :
    d * span d u v * |sym d u v m x - sym d u v n y| ≤ 500000*t := by
  have hd₁ : 0 ≤ span d u v := by unfold span;positivity
  have he : d * span d u v * |sym d u v m x - sym d u v n x| ≤ 70400*t := by
    refine (mul_le_mul_of_nonneg_left (sym_lip hd u v m n x) (by positivity)).trans ?_
    field_simp
    linarith only [mul_le_mul hs hm (abs_nonneg _) (by norm_num)]
  have hy := sym_stable hd u v n n x y
  rw [sub_self,abs_zero,mul_zero,zero_div,zero_add] at hy
  have h₁ : d^2 * |sym d u v n x - sym d u v n y| ≤ 72600*t := by
    rw [le_div_iff₀ (by positivity)] at hy
    linarith only [hy,hw]
  have h₂ : d * |x| * |sym d u v n x - sym d u v n y| ≤ 8800*t := by
    refine (mul_le_mul_of_nonneg_left (even_step hd u v n x y) (by positivity)).trans ?_
    have h₀ : |x| * abs (|x|-|y|) ≤ |x^2-y^2| := by
      rw [←sq_abs x,←sq_abs y,sq_sub_sq,abs_mul,abs_of_nonneg (show 0 ≤ |x|+|y| by positivity)]
      exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg y]) (abs_nonneg _)
    field_simp
    linarith only [h₀,hw]
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (sym d u v n x) _) (by positivity)).trans ?_
  linarith only [he,h₁,h₂,ht,mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs' hd.le) (abs_nonneg (sym d u v n x - sym d u v n y))]

theorem fix_estimate (hσ : σ^2=1) (hd : 0 < d) (hd' : d ≤ 1/1000)
    (hu : Good d u) (hv : Good d v) (ht : 0 ≤ t)
    (ht' : 100000*t < d*span d u v)
    (hk : Thin t k) (hl : Thin t l) (hk' : Thin t k') (hl' : Thin t l') (hp : k+l=k'+l')
    (he : pattern σ d u v k l ≠ 0) :
    0 < σ*s k'.1 ∧ 0 < σ*s l'.1 ∧
    |mid k.2 l.2 - mid k'.2 l'.2| ≤ 4400*t ∧ |half k.2 l.2 ^ 2 - half k'.2 l'.2 ^ 2| ≤ 1100*t := by
  have hs := (span_bounds hd hd' hu hv).2
  have ht₀ : t ≤ 1/2000 := by linarith only [ht',hd',mul_le_mul_of_nonneg_left hs hd.le]
  obtain ⟨hi,hj,hm⟩ := panel_mean hσ hd hd' hu hv (by linarith) hk hl he
  have hm₀ : 1000*t < mean k.1 l.1 := by linarith
  obtain ⟨ha,hb⟩ := oriented hσ hi hj ht ht₀ hm₀ hk hl hk' hl' hp
  have hh := (regular hσ hi hj ht (by linarith) hm₀ hk hl hk' hl' hp).2.2
  exact ⟨ha,hb,sine_estimate ht (geometry hσ hi hj).2.2 hh (congrArg Prod.snd hp)⟩

theorem fixed_pair (hσ : σ^2=1) (hd : 0 < d) (hd' : d ≤ 1/1000)
    (hu : Good d u) (hv : Good d v) (ht : 0 ≤ t)
    (hk : Thin t k) (hl : Thin t l) (hk' : Thin t k') (hl' : Thin t l')
    (hp : k+l=k'+l') :
    d * span d u v * |pattern σ d u v k l - pattern σ d u v k' l'| ≤ 500000*t := by
  have hs := span_bounds hd hd' hu hv
  have hs' := hd.trans_le hs.1
  by_cases ht' : 100000*t < d*span d u v
  · have aux (a b a' b' : Site L) (ha : Thin t a) (hb : Thin t b)
        (ha' : Thin t a') (hb' : Thin t b') (hp : a+b=a'+b') (he : pattern σ d u v a b ≠ 0) :
        d * span d u v * |pattern σ d u v a b - pattern σ d u v a' b'| ≤ 500000*t := by
      obtain ⟨hx,hy,hm,hw⟩ := fix_estimate hσ hd hd' hu hv ht ht' ha hb ha' hb' hp he
      obtain ⟨hx',hy',_⟩ := fix_estimate hσ hd hd' hu hv ht ht' ha hb ha hb rfl he
      rw [pattern_eq _ _ _ hx' hy',pattern_eq _ _ _ hx hy]
      exact sym_separated hd _ _ _ _ ht hs.2 (separation hd he).1 hm hw
    by_cases h : pattern σ d u v k l ≠ 0
    · exact aux _ _ _ _ hk hl hk' hl' hp h
    by_cases h' : pattern σ d u v k' l' ≠ 0
    · rw [abs_sub_comm]
      exact aux _ _ _ _ hk' hl' hk hl hp.symm h'
    rw [not_ne_iff.mp h,not_ne_iff.mp h',sub_zero,abs_zero,mul_zero]
    positivity
  have h₀ := (abs_sub ..).trans (add_le_add
    (pattern_bound σ d u v k l) (pattern_bound σ d u v k' l'))
  exact (mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ d*span d u v)).trans
    (by linarith)

end Side
end Moat
