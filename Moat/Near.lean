module

public import Moat.Eliminate

/-! # Quantitative control by at most four centers in the periodic zone
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour MeasureTheory

namespace LZ

namespace Mid

variable {q k : Momentum} {s : ℝ}

theorem circle_diff {u v x y : ℝ} (he : u^2+x^2 = v^2+y^2) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |y| * |(|x| - |y|)| ≤ 2 * |u-v| := by
  have he' : (|x|+|y|) * (|x|-|y|) = -(u-v)*(u+v) := by
    nlinarith [sq_abs x,sq_abs y]
  calc
    _ ≤ (|x|+|y|) * |(|x|-|y|)| :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _)
    _ = |(|x|+|y|) * (|x|-|y|)| := by rw [abs_mul,abs_of_nonneg (add_nonneg
      (abs_nonneg x) (abs_nonneg y))]
    _ ≤ _ := by
      rw [he',abs_mul,abs_neg,mul_comm]
      exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)

theorem circle_dist {u v x y : ℝ} (he : u^2+x^2 = v^2+y^2) (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hy : 1/2 ≤ y) : |(|x| - y)| ≤ 4 * |u-v| := by
  have h := circle_diff he hu hv
  rw [abs_of_nonneg (by linarith : 0 ≤ y)] at h
  nlinarith [abs_nonneg (|x|-y)]

theorem match_sign (u v : ℝ) : ∃ d : Bool, |u-sign d*v| = |(|u|-|v|)| := by
  rcases le_total 0 u with hu|hu <;> rcases le_total 0 v with hv|hv
  · exact ⟨false, by simp [sign,abs_of_nonneg hu,abs_of_nonneg hv]⟩
  · exact ⟨true, by simp [sign,abs_of_nonneg hu,abs_of_nonpos hv]⟩
  · refine ⟨true,?_⟩
    rw [abs_of_nonpos hu,abs_of_nonneg hv,←abs_neg (-u-v)]
    simp [sign,sub_eq_add_neg,add_comm]
  · refine ⟨false,?_⟩
    rw [abs_of_nonpos hu,abs_of_nonpos hv,←abs_neg (-u- -v)]
    simp [sign,sub_eq_add_neg,add_comm]

theorem horiz_close (hq : q ∈ curve) (hs : radius q k ≤ s) :
    |Y q k - B q| ≤ 2*(s + A q * |a q - X q k|) := by
  have he : B q*(Y q k - B q) = horizontal q k + A q*(a q-X q k) := by
    rw [horizontal]
    nlinarith [b_circle q,product hq]
  have hb := B_ge hq
  have h : B q * |Y q k-B q| ≤ s+A q*|a q-X q k| := by
    have h := (abs_add_le (horizontal q k) (A q*(a q-X q k))).trans
      (add_le_add_left (legs hs).1 _)
    rw [←he,abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ B q by linarith),
      abs_of_nonneg (A_nonneg hq)] at h
    exact h
  nlinarith [abs_nonneg (Y q k-B q)]

theorem vert_close (hq : q ∈ curve) (k : Momentum) (d : Bool) :
    vertical q k = a q*(U q k-sign d*A q) + b q*(V q k+sign d*b q) := by
  rw [vertical]
  linear_combination (sign d) * product hq

def Window (q k : Momentum) (s : ℝ) (r d : Bool) : Prop :=
    |b q| * |X q k - sign r*a q| ≤ 360*s ∧
    |b q| * |U q k - sign d*A q| ≤ 90*s ∧
    |b q| * |Y q k - B q| ≤ 22*s ∧
    |b q| * |V q k + sign d*b q| ≤ 44*s

theorem first_window (hq : q ∈ curve) (hj : 0 < J q) (hs : radius q k ≤ s)
    (hh : a q ≤ A q) : ∃ d, Window q k s false d := by
  have hp := (radius_nonneg q k).trans hs
  obtain ⟨hA,ha⟩ := small_a hq hh
  obtain ⟨d,hd⟩ := match_sign (U q k) (A q)
  have he := x_first hq hj hs hh
  have h₀ := abs_nonneg (b q)
  have h₁ := circle_dist (show X q k^2+U q k^2 = a q^2+A q^2 by
    linarith [x_circle q k,a_circle q]) (X_le q k) (abs_sin_le_one _) hA
  rw [abs_of_nonneg (A_nonneg hq)] at hd
  rw [abs_sub_comm (X q k),←hd] at h₁
  have hu : |b q| * |U q k-sign d*A q| ≤ 40*s := by
    linarith [mul_le_mul_of_nonneg_left h₁ h₀]
  have hy : |b q| * |Y q k-B q| ≤ 22*s := by
    have h₂ := mul_le_mul_of_nonneg_left (horiz_close hq hs) h₀
    have h₃ := mul_le_mul_of_nonneg_right (A_le q)
      (mul_nonneg h₀ (abs_nonneg (a q-X q k)))
    linarith [mul_le_mul_of_nonneg_right (b_le q) hp]
  have hv : |b q| * |V q k+sign d*b q| ≤ 41*s := by
    have hm := abs_sub (vertical q k) (a q * (U q k-sign d*A q))
    rw [vert_close hq k d,add_sub_cancel_left,abs_mul,←vert_close hq k d,abs_mul,
      abs_of_nonneg (a_nonneg hq)] at hm
    linarith [(legs hs).2,mul_le_mul_of_nonneg_right ha (abs_nonneg (U q k-sign d*A q))]
  refine ⟨d,?_,by linarith,hy,by linarith⟩
  rw [sign,ite_eq_right (by decide),one_mul,abs_sub_comm]
  linarith

theorem second_close (hq : q ∈ curve) (hj : 0 < J q) (hs : radius q k ≤ s)
    (hh : A q ≤ a q) : |Y q k-B q| ≤ 22*s := by
  have hp := (radius_nonneg q k).trans hs
  have hA := A_nonneg hq
  suffices A q * |a q-X q k| ≤ 10*s by linarith [horiz_close hq hs]
  rcases le_or_gt 0 (X q k) with hx|hx
  · exact (mul_le_of_le_one_left (abs_nonneg _) (A_le q)).trans (x_second hq hs hh hx)
  · have hb := (other_representative hq hj hs hh hx).1
    have ht : |a q-X q k| ≤ 2 :=
      (abs_sub _ _).trans (by linarith [X_le q k,show |a q| ≤ 1 from abs_sin_le_one _])
    nlinarith

theorem choose_xsign (hq : q ∈ curve) (hj : 0 < J q) (hs : radius q k ≤ s)
    (hh : A q ≤ a q) : ∃ r, (s ≤ tiny q → r = false) ∧
      |X q k-sign r*a q| = |(|X q k|-a q)| := by
  rcases le_or_gt 0 (X q k) with hx|hx
  · exact ⟨false,fun _ => rfl,by simp [sign,abs_of_nonneg hx]⟩
  · refine ⟨true,fun h => False.elim ((not_le.mpr (other_representative hq hj hs hh hx).2) h),?_⟩
    rw [abs_of_neg hx,←abs_neg (-X q k - a q)]
    simp [sign,add_comm]

theorem second_window (hq : q ∈ curve) (hj : 0 < J q) (hs : radius q k ≤ s)
    (hh : A q ≤ a q) : ∃ r d, (s ≤ tiny q → r = false) ∧ Window q k s r d := by
  have hp := (radius_nonneg q k).trans hs
  obtain ⟨ha,hab⟩ := small_A hq hh
  have hy := second_close hq hj hs hh
  obtain ⟨d,hd⟩ := match_sign (V q k) (-b q)
  rw [mul_neg,sub_neg_eq_add,abs_neg] at hd
  have hv : |b q| * |V q k+sign d*b q| ≤ 44*s := by
    have he := circle_diff (show Y q k^2+V q k^2=B q^2+b q^2 by
      linarith [y_circle q k,b_circle q]) (Y_le q k) (show |B q| ≤ 1 from abs_cos_le_one _)
    rw [hd]
    linarith
  have hu : |U q k-sign d*A q| ≤ 90*s := by
    have hm := abs_sub (vertical q k) (b q*(V q k+sign d*b q))
    rw [vert_close hq k d,add_sub_cancel_right,abs_mul,←vert_close hq k d,abs_mul,
      abs_of_nonneg (a_nonneg hq)] at hm
    nlinarith [(legs hs).2,abs_nonneg (U q k-sign d*A q)]
  obtain ⟨r,hr,hr'⟩ := choose_xsign hq hj hs hh
  refine ⟨r,d,hr,?_,(mul_le_of_le_one_left (abs_nonneg _) (b_le q)).trans hu,
    (mul_le_of_le_one_left (abs_nonneg _) (b_le q)).trans hy,hv⟩
  have he := circle_dist (show U q k^2+X q k^2=(sign d*A q)^2+a q^2 by
    rw [mul_pow,sign_sq]
    linarith [a_circle q,x_circle q k]) (U_le q k)
    (by rw [abs_mul,abs_sign,one_mul]; exact abs_cos_le_one _) ha
  rw [hr']
  exact (mul_le_of_le_one_left (abs_nonneg _) (b_le q)).trans (by linarith)

theorem windows (hq : q ∈ curve) (hj : 0 < J q) (hs : radius q k ≤ s) :
    ∃ r d, (s ≤ tiny q → r = false) ∧ Window q k s r d := by
  rcases le_total (a q) (A q) with hh|hh
  · obtain ⟨d,h⟩ := first_window hq hj hs hh
    exact ⟨false,d,fun _ => rfl,h⟩
  · exact second_window hq hj hs hh

end Mid
end LZ
end Moat
