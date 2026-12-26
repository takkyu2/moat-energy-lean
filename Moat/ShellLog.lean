module

public import Moat.AtlasLog

/-! # The horizontal logarithm with movable endpoints
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Atlas
open MeasureTheory
variable {B : ℕ} [NeZero B] {a b h D r σ : ℝ}

theorem inner_half (hr : 0 < r) (hr' : r < 1) (hσ : |σ| = 1)
    (hs : step B ≤ (1-r)*h) (hd : D ≤ 1) (ha : h + step B ≤ a) (hb : b + step B ≤ D) (hab : a ≤ b) :
    r * log (b/a) ≤ step B * ∑ i : ZMod B, half σ h D i := by
  have hstep := step_pos B
  have hh := pos_of_mul_pos_right ((step_pos B).trans_le hs) (by linarith : 0 ≤ 1-r)
  have hf : IntegrableOn (fun x => x⁻¹) (Set.Icc a b) := by
    exact ((continuousOn_id : ContinuousOn (fun x : ℝ => x) (Set.Icc a b)).inv₀ (fun x hx => (show 0 < x by linarith [hx.1]).ne')).integrableOn_Icc
  have hu : (∫ x in Set.Icc a b, x⁻¹) = log (b/a) := by
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (hab),
      integral_inv_of_pos (by linarith) (by linarith)]
  have hn := abs_pos.mp (show 0 < |σ| by rw [hσ];norm_num)
  rw [←hu,←integral_const_mul,←one_mul (∫ x in Set.Icc a b, r*x⁻¹),←hσ]
  refine affine (a := 0) measurableSet_Icc (hf.const_mul _) hn ?_ (half_pos σ h D) ?_
  · intro x hx
    have hb : |σ*x| ≤ 1 := by rw [abs_mul,hσ,one_mul,abs_le];constructor <;> linarith [hx.1,hx.2]
    exact ⟨by linarith [(abs_le.mp hb).1,two_le_pi],by linarith [(abs_le.mp hb).2,two_le_pi]⟩
  intro x hx i hi
  rw [zero_add] at hi
  have ht : |σ*node i - x| ≤ step B := by
    have he : σ^2 = 1 := by rw [←sq_abs,hσ,one_pow]
    rw [show σ * node i - x = σ * (node i - σ*x) by linear_combination x * he,abs_mul,hσ,one_mul]
    exact hi
  have hk := (abs_le.mp ht)
  have h₁ : h ≤ σ * node i := by linarith [hx.1]
  have h₂ : σ * node i ≤ D := by linarith [hx.2]
  have hx' : 0 < x := by linarith [hx.1]
  rw [half,ite_eq_left ⟨h₁,h₂⟩,←one_mul |node i|,←hσ,←abs_mul,abs_of_pos (hh.trans_le h₁),←div_eq_mul_inv,
    div_le_div_iff₀ hx' (hh.trans_le h₁),hσ,one_mul]
  nlinarith [hx.1,mul_le_mul_of_nonneg_left hk.2 hr.le,
    mul_le_mul_of_nonneg_left hs hr.le,mul_nonneg (sub_nonneg.mpr hr'.le)
      (show 0 ≤ x - r*h by nlinarith [hx.1])]

theorem inner_total (hr : 0 < r) (hr' : r < 1)
    (hs : step B ≤ (1-r)*h) (hd : D ≤ 1) (ha : h + step B ≤ a) (hb : b + step B ≤ D) (hab : a ≤ b) :
    2*r * log (b/a) ≤ step B * ∑ i : ZMod B, reciprocal h D i := by
  have hstep := step_pos B
  have hh := pos_of_mul_pos_right ((step_pos B).trans_le hs) (by linarith : 0 ≤ 1-r)
  have h₁ := inner_half hr hr' (σ := 1) (by norm_num) hs hd ha hb hab
  have h₂ := inner_half hr hr' (σ := -1) (by norm_num) hs hd ha hb hab
  have he (i : ZMod B) : reciprocal h D i = half 1 h D i + half (-1) h D i := by
    simp only [reciprocal,half,one_mul,neg_mul]
    rcases le_total 0 (node i) with hi | hi
    · simp [abs_of_nonneg hi,show ¬h ≤ -node i by linarith]
    · simp [abs_of_nonpos hi,show ¬h ≤ node i by linarith]
  simp_rw [he,sum_add_distrib]
  linarith


theorem interior (hr : 1/2 ≤ r) (hr' : r < 1)
    (hs : step B ≤ (1-r)*h) (hD : 4*h ≤ D) (hd : D ≤ 1) :
    2*r * log (r^2*D/h) ≤ step B * ∑ i : ZMod B, reciprocal h D i := by
  have hp : 0 < r := by linarith
  have hh := pos_of_mul_pos_right ((step_pos B).trans_le hs) (by linarith : 0 ≤ 1-r)
  have ha : h + step B ≤ h/r := by
    rw [le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right hs hp.le, mul_nonneg hh.le (sq_nonneg (1-r))]
  have hb : r*D + step B ≤ D := by
    nlinarith only [hs,mul_le_mul_of_nonneg_left (show h ≤ D by linarith) (sub_nonneg.mpr hr'.le)]
  have hc : h/r ≤ r*D := by
    rw [div_le_iff₀ hp]
    linarith only [hD,mul_le_mul_of_nonneg_right
      (show 1/4 ≤ r^2 by nlinarith) (show 0 ≤ D by linarith)]
  rw [show r^2*D/h = r*D/(h/r) by field_simp]
  exact inner_total hp hr' hs hd ha hb hc

end Atlas
end Moat
