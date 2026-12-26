module

public import Moat.SideRecovery

/-! # Oriented smooth windows indexed by the tangential sine
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Side
open Moat.Chords Moat.Window
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {t σ d u v : ℝ}

def Good (d u : ℝ) := 3*d ≤ |u| ∧ |u| ≤ 9/10
def span (d u v : ℝ) := d + |u-v|

def panel (σ d u : ℝ) (k : Site L) : ℝ :=
  if 0 < σ*s k.1 then psi d u (s k.2) else 0

def pattern (σ d u v : ℝ) (k l : Site L) : ℝ :=
  (panel σ d u k * panel σ d v l + panel σ d u l * panel σ d v k)/2

omit [NeZero L] in
theorem panel_bound (σ d u : ℝ) (k : Site L) : |panel σ d u k| ≤ 1 := by
  unfold panel
  split
  · exact psi_abs ..
  · norm_num

omit [NeZero L] in
theorem panel_active (hd : 0 < d) (h : panel σ d u k ≠ 0) :
    0 < σ*s k.1 ∧ |s k.2 - u| < 2*d := by
  unfold panel at h
  split at h
  · exact ⟨by assumption, psi_active hd h⟩
  · contradiction

omit [NeZero L] in
theorem pattern_eq (u v d : ℝ) (hk : 0 < σ*s k.1) (hl : 0 < σ*s l.1) :
    pattern σ d u v k l = sym d u v (mid k.2 l.2) (half k.2 l.2) := by
  have he : mid k.2 l.2 + half k.2 l.2 = s k.2 := by unfold mid half;ring
  have hf : mid k.2 l.2 - half k.2 l.2 = s l.2 := by unfold mid half;ring
  simp only [pattern,panel,ite_eq_left hk,ite_eq_left hl,sym,Window.prod,he,hf,sub_neg_eq_add,←sub_eq_add_neg]

omit [NeZero L] in
theorem pattern_bound (σ d u v : ℝ) (k l : Site L) : |pattern σ d u v k l| ≤ 1 := by
  have he (x y : Site L) : |panel σ d u x * panel σ d v y| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (panel_bound ..)).trans (panel_bound ..)
  rw [pattern,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num)]
  exact (abs_add_le ..).trans (by linarith [he k l,he l k])

omit [NeZero L] in
theorem span_bounds (hd : 0 < d) (hd' : d ≤ 1/1000) (hu : Good d u) (hv : Good d v) :
    d ≤ span d u v ∧ span d u v ≤ 2 := by
  unfold span
  exact ⟨by linarith only [abs_nonneg (u-v)],
    by linarith only [hd,hd',abs_sub u v,hu.2,hv.2]⟩

omit [NeZero L] in
theorem face_of_panel (hσ : σ^2=1) (hd : 0 < d) (hd' : d ≤ 1/1000) (hu : Good d u)
    (ht : t ≤ 1/100) (hk : Thin t k) (he : panel σ d u k ≠ 0) :
    Face σ k ∧ d ≤ |s k.2| := by
  obtain ⟨hp,hq⟩ := panel_active hd he
  have hs : |s k.2| ≤ 19/20 := by linarith [hu.2,abs_sub_abs_le_abs_sub (s k.2) u]
  have hc : 1/4 ≤ c k.2 := by
    have h₀ : -(1/100) ≤ c k.2 := by
      linarith [(abs_le.mp hk.equation).1,(abs_le.mp (c_range k.1)).2]
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs] at h₁
    by_contra! hn
    nlinarith only [cs k.2,h₁,mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr hn.le)]
  have hx : |c k.1| ≤ 4/5 := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hk.equation,(abs_le.mp (c_range k.2)).2]
  have hh := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hh
  have hh' : (σ*s k.1)^2 + c k.1 ^ 2 = 1 := by rw [mul_pow,hσ,one_mul,cs]
  refine ⟨⟨by nlinarith only [hh,hh',hp],hc⟩,?_⟩
  linarith [hu.1,abs_sub_abs_le_abs_sub u (s k.2),abs_sub_comm u (s k.2)]

omit [NeZero L] in
theorem linked (_hd : 0 < d) (h : pattern σ d u v k l ≠ 0) :
    panel σ d u k ≠ 0 ∧ panel σ d v l ≠ 0 ∨
    panel σ d u l ≠ 0 ∧ panel σ d v k ≠ 0 := by
  by_contra hn
  rw [not_or,←mul_ne_zero_iff,←mul_ne_zero_iff,not_ne_iff,not_ne_iff] at hn
  exact h (by rw [pattern,hn.1,hn.2];ring)

omit [NeZero L] in
theorem separation (hd : 0 < d) (h : pattern σ d u v k l ≠ 0) :
    span d u v ≤ 5*d+2*|half k.2 l.2| ∧ 2*|half k.2 l.2| ≤ span d u v + 3*d := by
  have he {a b : ℝ} (ha : |a-u| < 2*d) (hb : |b-v| < 2*d) :
      d+|u-v| ≤ 5*d+|a-b| ∧ |a-b| ≤ d+|u-v|+3*d := by
    have ha' := abs_lt.mp ha
    have hb' := abs_lt.mp hb
    constructor
    · rw [show d + |u-v| ≤ 5*d+|a-b| ↔ |u-v| ≤ 4*d+|a-b| by constructor <;> intro h <;> linarith,abs_le]
      constructor <;> linarith [le_abs_self (a-b),neg_le_abs (a-b)]
    · rw [abs_le]
      constructor <;> linarith [le_abs_self (u-v),neg_le_abs (u-v)]
  rw [half,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_div_cancel₀ _ two_ne_zero]
  rcases linked hd h with ⟨hx,hy⟩|⟨hx,hy⟩
  · exact he (panel_active hd hx).2 (panel_active hd hy).2
  rw [abs_sub_comm]
  exact he (panel_active hd hx).2 (panel_active hd hy).2

omit [NeZero L] in
theorem panel_mean (hσ : σ^2=1) (hd : 0 < d) (hd' : d ≤ 1/1000)
    (hu : Good d u) (hv : Good d v) (ht : t ≤ 1/100)
    (hk : Thin t k) (hl : Thin t l) (h : pattern σ d u v k l ≠ 0) :
    Face σ k ∧ Face σ l ∧ d*span d u v ≤ 20*(mean k.1 l.1+t) := by
  have he : (Face σ k ∧ d ≤ |s k.2|) ∧ (Face σ l ∧ d ≤ |s l.2|) := by
    rcases linked hd h with ⟨hx,hy⟩|⟨hx,hy⟩
    · exact ⟨face_of_panel hσ hd hd' hu ht hk hx,face_of_panel hσ hd hd' hv ht hl hy⟩
    exact ⟨face_of_panel hσ hd hd' hv ht hk hy,face_of_panel hσ hd hd' hu ht hl hx⟩
  refine ⟨he.1.1,he.2.1,?_⟩
  have hx : d*span d u v ≤ d*(5*d+|s k.2|+|s l.2|) := by
    apply mul_le_mul_of_nonneg_left _ hd.le
    have hh := (separation hd h).1
    rw [half,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_div_cancel₀ _ two_ne_zero] at hh
    linarith only [hh,abs_sub (s k.2) (s l.2)]
  have hb : d*span d u v ≤ 4*(s k.2^2 + s l.2^2) := by
    rw [←sq_abs,←sq_abs (s l.2)]
    nlinarith only [hx,he.1.2,he.2.2,hd]
  unfold mean
  linarith only [hb,cs k.2,cs l.2,sq_nonneg (1-c k.2),sq_nonneg (1-c l.2),
    (abs_le.mp hk.equation).1,(abs_le.mp hl.equation).1,sq_nonneg (s k.2),sq_nonneg (s l.2)]

end Side
end Moat
