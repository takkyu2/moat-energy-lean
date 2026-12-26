module

public import Moat.SideEnvelope
public import Moat.SideGrid
public import Moat.AveragedWindows

/-! # Uniform and distance-dependent estimates on the entire family
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Side
open Moat.Chords Moat.Window
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {t σ d u v : ℝ}


open Moat.Spectral

def formMask (L : ℕ) (σ d : ℝ) : VectorMask L (CenterIndex d) (CenterIndex d) :=
  fun i j => pattern σ d (point i) (point j)

def liftedMask (L : ℕ) [NeZero L] (σ d : ℝ) : VectorMask L (CenterIndex d) (CenterIndex d) :=
  fun i j k l => Chords.extend (rate d (point i) (point j)) (formMask L σ d i j) (k+l)

omit [NeZero L] in
theorem count_panels (σ : ℝ) (hd : 0 < d) (k : Site L) :
    ∑ i : CenterIndex d, hit (panels σ i k) ≤ 5 := by
  have he := Nat.cast_le (α:=ℝ) |>.mpr (panels_support σ hd k)
  rw [←sum_boole] at he
  simpa only [hit,ite_not,Nat.cast_ofNat] using he

omit [NeZero L] in
theorem count_form (σ : ℝ) (hd : 0 < d) (k q : Site L) :
    ∑ i, ∑ j, hit (formMask L σ d i j k q) ≤ 50 := by
  have hh (p r : Site L) :
      ∑ i : CenterIndex d, ∑ j : CenterIndex d, hit (panels σ i p) * hit (panels σ j r) ≤ 25 := by
    simp only [←mul_sum,←sum_mul]
    exact (mul_le_mul (count_panels σ hd p) (count_panels σ hd r)
      (sum_nonneg fun _ _ => hit_pos _) (by norm_num)).trans_eq (by norm_num)
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => hit_pair
    (panels σ i k) (panels σ j q) (panels σ i q) (panels σ j k)).trans ?_
  simp only [sum_add_distrib]
  linarith only [hh k q,hh q k]

theorem count_lifted (hd : 0 < d) (hd' : d ≤ 1/1000) (hσ : σ^2 = 1) (k q : Site L) :
    ∑ i, ∑ j, hit (liftedMask L σ d i j k q) ≤ 50 := by
  refine le_trans ?_ (count_form σ hd (best (k+q)).1 (best (k+q)).2)
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have h := (pattern_compatible hσ hd hd' (good i) (good j)).support
    (rate_pos hd (point i) (point j)).le (k+q)
  exact hit_mono h.1 h.2

theorem lifted_bound (hσ : σ^2 = 1) (hd : 0 < d) (hd' : d ≤ 1/1000)
    (i j : CenterIndex d) (k q : Site L) :
    |liftedMask L σ d i j k q| ≤ 1 := by
  have hh := (pattern_compatible hσ hd hd' (good i) (good j)).support
    (rate_pos hd _ _).le (k+q)
  unfold liftedMask formMask
  rw [abs_of_nonneg hh.1]
  exact hh.2.trans (le_trans (le_abs_self _) (pattern_bound ..))

def allowance (d t r : ℝ) (k q : Site L) :=
  100000000000 * min 1 (r / d^2 * weight d t k q)

omit [NeZero L] in
theorem allowed (hd : 0 < d) {r b C : ℝ} (hr : 0 ≤ r)
    (hc' : C ≤ 32) (hb : |b| ≤ 2)
    (h : |b| ≤ C*rate d u v*r)
    (hs : b ≠ 0 → 100000000*t ≤ d^2 → Close d u v k l) :
    100 * |b| ≤ allowance d t r k l := by
  have hw := weight_nonneg hd t k l
  unfold allowance
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 100000000000),le_min_iff]
  refine ⟨by linarith,?_⟩
  by_cases hz : b = 0
  · rw [hz,abs_zero,mul_zero]
    positivity
  refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hc' (weighted_rate hd (hs hz)) (rate_pos hd u v).le
      (by norm_num)) hr)) (by norm_num : (0:ℝ) ≤ 100)).trans ?_
  field_simp
  nlinarith only [mul_nonneg hw hr]

omit [NeZero L] in
theorem allowance_pos (hd : 0 < d) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) (k l : Site L) :
    0 ≤ allowance d t r k l := by
  have := weight_nonneg hd t k l
  unfold allowance
  positivity

theorem form_error (hσ : σ^2 = 1) (hd : 0 < d) (hd' : d ≤ 1/1000) (ht : 0 ≤ t)
    (hk : Thin (3*t) k) (hl : Thin t l) :
    (∑ i, ∑ j, |(formMask L σ d - liftedMask L σ d) i j k l|) ≤ allowance d t t k l := by
  refine (count_err (fun i j => formMask L σ d i j k l)
    (fun i j => liftedMask L σ d i j k l) (count_form σ hd k l)
    (count_lifted hd hd' hσ k l) (show 0 ≤ allowance d t t k l /100
      from div_nonneg (allowance_pos hd ht ..) (by norm_num)) (fun i j => ?_)).trans_eq (by ring)
  have he := (pattern_compatible hσ hd hd' (good i) (good j)).error
    (rate_pos hd _ _).le k l
  have hr : radius k l ≤ 4*t :=
    (add_le_add (show height k ≤ _ from hk) (show height l ≤ _ from hl)).trans_eq (by ring)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 100),mul_comm]
  refine allowed (u:=point i) (v:=point j) hd ht (by norm_num : (8:ℝ) ≤ 32) ?_ ?_ ?_
  · exact ((abs_sub ..).trans (add_le_add (pattern_bound ..) (lifted_bound hσ hd hd' i j k l))).trans_eq
      (by norm_num)
  · exact he.trans ((mul_le_mul_of_nonneg_left hr
      (mul_nonneg (by norm_num) (rate_pos hd _ _).le)).trans_eq (by ring))
  intro hn ht'
  by_cases hx : formMask L σ d i j k l ≠ 0
  · exact raw_close hd hd' (good i) (good j) hx
  exact extend_close hσ hd hd' (good i) (good j) ht ht' hk hl
    (by rw [gap_zero];positivity : gap (k+l) (k+l) ≤ 32*t)
    (show liftedMask L σ d i j k l ≠ 0 from fun hy => hn
      (sub_eq_zero.mpr ((not_ne_iff.mp hx).trans hy.symm)))

theorem lifted_shift (hσ : σ^2 = 1) (hd : 0 < d) (hd' : d ≤ 1/1000)
    {r : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t)
    (hk : Thin (3*t) k) (hl : Thin t l) {z : Site L} (hz : Tiny (4*r) z) :
    (∑ i, ∑ j, |liftedMask L σ d i j k l - liftedMask L σ d i j (k+z) l|) ≤
      allowance d t r k l := by
  refine (count_err (fun i j => liftedMask L σ d i j k l)
    (fun i j => liftedMask L σ d i j (k+z) l) (count_lifted hd hd' hσ k l)
    (count_lifted hd hd' hσ (k+z) l) (show 0 ≤ allowance d t r k l /100
      from div_nonneg (allowance_pos hd hr ..) (by norm_num)) (fun i j => ?_)).trans_eq (by ring)
  have hg : gap (k+l) (k+z+l) ≤ 16*r := by
    rw [add_right_comm k z l,gap_comm]
    exact (gap_tiny _ hz).trans_eq (by ring)
  have ht := hr.trans hrt
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 100),mul_comm]
  refine allowed (u:=point i) (v:=point j) hd hr (by norm_num : (32:ℝ) ≤ 32) ?_ ?_ ?_
  · exact ((abs_sub ..).trans (add_le_add
      (lifted_bound hσ hd hd' i j k l) (lifted_bound hσ hd hd' i j (k+z) l))).trans_eq (by norm_num)
  · exact (extend_lip (rate_pos hd _ _).le _ _ _).trans ((mul_le_mul_of_nonneg_left hg
      (mul_nonneg (by norm_num) (rate_pos hd _ _).le)).trans_eq (by ring))
  intro hn ht'
  by_cases hx : liftedMask L σ d i j k l ≠ 0
  · exact extend_close hσ hd hd' (good i) (good j) ht ht' hk hl
      (by rw [gap_zero];positivity : gap (k+l) (k+l) ≤ 32*t) hx
  have hh : liftedMask L σ d i j (k+z) l ≠ 0 := by
    intro hy
    rw [not_ne_iff.mp hx,hy,sub_zero] at hn
    contradiction
  exact extend_close hσ hd hd' (good i) (good j) ht ht' hk hl
    (by linarith : gap (k+l) (k+z+l) ≤ 32*t) hh

theorem lifted_average (hσ : σ^2=1) (hd : 0 < d) (hd' : d ≤ 1/1000)
    {r : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t)
    (hk : Thin (3*t) k) (hl : Thin t l)
    {Z : Finset (Site L)} (hz : 0 < (Z.card:ℝ)) (hm : ∀ z ∈ Z, Tiny (4*r) z) :
    (∑ i, ∑ j, |(liftedMask L σ d - smear Z (liftedMask L σ d)) i j k l|) ≤
      allowance d t r k l :=
  vector_average hz _ k l _ fun z h => lifted_shift hσ hd hd' hr hrt hk hl (hm z h)

omit [NeZero L] in
theorem allowance_uniform (hd : 0 < d) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) (k l : Site L) :
    allowance d t r k l ≤ 100000000000 * cap d r := by
  exact mul_le_mul_of_nonneg_left (min_le_min le_rfl
    (mul_le_of_le_one_right (by positivity) (weight_le hd t k l))) (by norm_num)

theorem allowance_sum (hd : 0 < d) (hd' : d ≤ 1/1000)
    (ht : 0 < t) (hL : 1 ≤ t*L) {r : ℝ} (hr : 0 ≤ r) (q : Site L) :
    ∑ k ∈ shell L (3*t), (allowance d t r k q)^2 ≤
      (100000000000*r/d^2)^2 * (400*t*volume L*(factor d t)^2) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weight_sum hd hd' ht hL q) (sq_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [←mul_pow]
  refine pow_le_pow_left₀ (allowance_pos hd hr ..) ?_ 2
  exact (mul_le_mul_of_nonneg_left (min_le_right ..)
    (by norm_num : (0:ℝ) ≤ 100000000000)).trans_eq (by ring)

end Side
end Moat
