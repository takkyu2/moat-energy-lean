module

public import Moat.Near

/-! # Angular recovery for the two intersections and their periodic representatives
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour MeasureTheory

namespace LZ

namespace Mid

theorem sine_bound_aux {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 3*π/4) : t ≤ 6*sin t := by
  have hp := sin_nonneg_of_mem_Icc (show t ∈ Set.Icc 0 π by constructor <;> linarith [pi_pos])
  rcases le_total t (π/2) with hl | hl
  · have h := mul_le_sin ht hl
    rw [div_mul_eq_mul_div,div_le_iff₀ pi_pos] at h
    nlinarith [pi_lt_four]
  · have h := mul_le_sin (show 0 ≤ π-t by linarith [pi_pos]) (by linarith)
    rw [sin_pi_sub,div_mul_eq_mul_div,div_le_iff₀ pi_pos] at h
    nlinarith [pi_lt_four]

theorem sine_bound {t : ℝ} (h : |t| ≤ 3*π/2) : |t| ≤ 12 * |sin (t/2)| := by
  have ht := sine_bound_aux (abs_nonneg (t/2)) (by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith)
  have he : sin |t/2| ≤ |sin (t/2)| := by
    rcases le_total 0 (t/2) with hl|hl
    · rw [abs_of_nonneg hl]; exact le_abs_self _
    · rw [abs_of_nonpos hl,sin_neg]; exact neg_le_abs _
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at ht he
  linarith

theorem chord_sq (x y : ℝ) :
    4 * sin ((x-y)/2)^2 = (cos x-cos y)^2 + (sin x-sin y)^2 := by
  rw [sin_sq_eq_half_sub,mul_div_cancel₀ _ two_ne_zero,cos_sub]
  nlinarith [sin_sq_add_cos_sq x,sin_sq_add_cos_sq y]

theorem recover {x y β t : ℝ} (ht : 0 ≤ t) (hβ : 0 ≤ β) (h : |x-y| ≤ 3*π/2)
    (hc : β * |cos x - cos y| ≤ t) (hs : β * |sin x - sin y| ≤ t) :
    β * |x-y| ≤ 12*t := by
  have h₁ := pow_le_pow_left₀ (by positivity) hc 2
  have h₂ := pow_le_pow_left₀ (by positivity) hs 2
  rw [mul_pow,sq_abs] at h₁ h₂
  have h₃ : β * |sin ((x-y)/2)| ≤ t := by
    apply le_of_sq_le_sq _ ht
    rw [mul_pow,sq_abs]
    nlinarith [congrArg (β^2 * ·) (chord_sq x y)]
  linarith [mul_le_mul_of_nonneg_left (sine_bound h) hβ]

variable {q k l : Momentum} {s : ℝ} {r d : Bool}

def center (q : Momentum) (d : Bool) := if d then -q else Q

theorem center_angle (hq : q ∈ curve) (d : Bool) :
    |(center q d).1| ≤ π/2 ∧ |(center q d).2| ≤ π/2 := by
  cases d
  · simp [center,Q,abs_of_pos pi_div_two_pos,pi_div_two_pos.le]
  · simpa [center] using principal hq

theorem center_values (q : Momentum) (d : Bool) :
    X q (center q d) = a q ∧ U q (center q d) = sign d * A q ∧
    Y q (center q d) = B q ∧ V q (center q d) = -(sign d*b q) := by
  have hx : (center q d).1-px q = sign d*(π/2-px q) := by
    cases d <;> simp [center,sign,Q,px]; ring
  have hy : (center q d).2-py q = sign d*(-py q) := by
    cases d <;> simp [center,sign,Q,py]; ring
  simp [X,U,Y,V,hx,hy,a,A,b,B,cos_pi_div_two_sub,sin_pi_div_two_sub]

theorem recover_center (hq : q ∈ curve) (hj : 0 < J q) (hk : k ∈ zone)
    (hp : 0 ≤ s) (hw : Window q k s false d) :
    ‖k - center q d‖ ≤ 10000*s/J q := by
  obtain ⟨hx,hu,hy,hv⟩ := hw
  simp only [sign,ite_eq_right (by decide : false ≠ true),one_mul] at hx
  obtain ⟨h₁,h₂,h₃,h₄⟩ := center_values q d
  obtain ⟨h₅,h₆⟩ := center_angle hq d
  have h₇ : |k.1| ≤ π := abs_le.mpr hk.1
  have h₈ : |k.2| ≤ π := abs_le.mpr hk.2
  have he (x y m : ℝ) (ha : |x| ≤ π) (hb : |y| ≤ π/2)
      (hc : |b q| * |cos (x-m)-cos (y-m)| ≤ 360*s)
      (hs : |b q| * |sin (x-m)-sin (y-m)| ≤ 360*s) :
      |x-y| ≤ 10000*s/J q := by
    have h₉ := recover (by positivity) (abs_nonneg _) (by
      rw [sub_sub_sub_cancel_right]
      linarith [abs_sub x y]) hc hs
    rw [sub_sub_sub_cancel_right] at h₉
    rw [le_div_iff₀ hj]
    linarith [mul_le_mul_of_nonneg_right (J_comp hq).2 (abs_nonneg (x-y))]
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  apply max_le
  · apply he _ _ (px q) h₇ h₅
    · change |b q| * |X q k - X q (center q d)| ≤ _
      rwa [h₁]
    · change |b q| * |U q k - U q (center q d)| ≤ _
      rw [h₂]
      linarith
  · apply he _ _ (py q) h₈ h₆
    · change |b q| * |Y q k - Y q (center q d)| ≤ _
      rw [h₃]
      linarith
    · change |b q| * |V q k - V q (center q d)| ≤ _
      rw [h₄,sub_neg_eq_add]
      linarith

theorem recover_tiny (hq : q ∈ curve) (hj : 0 < J q) (hk : k ∈ zone)
    (hs : radius q k ≤ s) (ht : s ≤ tiny q) :
    ∃ d, ‖k - center q d‖ ≤ 10000*s/J q := by
  obtain ⟨r,d,hr,hw⟩ := windows hq hj hs
  rw [hr ht] at hw
  exact ⟨d,recover_center hq hj hk ((radius_nonneg _ _).trans hs) hw⟩

theorem oscillation {x y t u : ℝ} (hu : 0 ≤ u) (hx : u * |x-t| ≤ s)
    (hy : u * |y-t| ≤ s) : u * |x-y| ≤ 2*s := by
  have hh := mul_le_mul_of_nonneg_left (abs_sub_le x t y) hu
  rw [abs_sub_comm t y] at hh
  linarith

theorem window_width (hq : q ∈ curve) (hj : 0 < J q) (hp : 0 ≤ s)
    (h : Window q k s r d) (h' : Window q l s r d) :
    (|k.1-l.1| ≤ π → |k.1-l.1| ≤ 20000*s/J q) ∧
    (|k.2-l.2| ≤ π → |k.2-l.2| ≤ 20000*s/J q) := by
  have hv := abs_nonneg (b q)
  have he (x y m : ℝ) (hx : |x-y| ≤ π)
      (hc : |b q| * |cos (x-m)-cos (y-m)| ≤ 720*s)
      (hs : |b q| * |sin (x-m)-sin (y-m)| ≤ 720*s) :
      |x-y| ≤ 20000*s/J q := by
    have hl := recover (by positivity) hv (by
      rw [sub_sub_sub_cancel_right]
      linarith [pi_pos]) hc hs
    rw [sub_sub_sub_cancel_right] at hl
    rw [le_div_iff₀ hj]
    linarith [mul_le_mul_of_nonneg_right (J_comp hq).2 (abs_nonneg (x-y))]
  obtain ⟨hx,hu,hy,hz⟩ := h
  obtain ⟨hx',hu',hy',hz'⟩ := h'
  rw [←sub_neg_eq_add] at hz hz'
  constructor
  · intro ht
    apply he _ _ (px q) ht
    · change |b q| * |X q k-X q l| ≤ _
      linarith [oscillation hv hx hx']
    · change |b q| * |U q k-U q l| ≤ _
      linarith [oscillation hv hu hu']
  · intro ht
    apply he _ _ (py q) ht
    · change |b q| * |Y q k-Y q l| ≤ _
      linarith [oscillation hv hy hy']
    · change |b q| * |V q k-V q l| ≤ _
      linarith [oscillation hv hz hz']

end Mid
end LZ
end Moat
