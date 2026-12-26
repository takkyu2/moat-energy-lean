module

public import Moat.LaurelBound

/-! # Inverting the dilute kinetic inequality with positive deficit terms
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Laurel

theorem positive_cost {c D n V d : ℝ} (hn : 0 < n) (hv : 0 < V)
    (hd : 0 < 1-2*d) (h : n*V/2 ≤ √D*√c+d*(n*V)) : 0 < D := by
  by_contra! hD
  rw [Real.sqrt_eq_zero_of_nonpos hD] at h
  linarith only [h,mul_pos hd (mul_pos hn hv)]

theorem invert {c D n V d a w : ℝ} (hn : 0 < n) (hv : 0 < V) (hw : 0 < w)
    (ha : 0 < a) (hc : 0 ≤ c) (hd : 0 < 1-2*d)
    (h : n*V/2 ≤ √D*√c+d*(n*V)) (he : c ≤ n^2*w/a*V) :
    a*(1-2*d)^2/4 ≤ w/V*D := by
  have hD := positive_cost hn hv hd h
  have hr : (1-2*d)*(n*V) ≤ 2*(√D*√c) := by linarith only [h]
  have h₂ := pow_le_pow_left₀ (by positivity) hr 2
  rw [mul_pow,mul_pow (2:ℝ),mul_pow (√_),sq_sqrt hD.le,sq_sqrt hc] at h₂
  have ht := h₂.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he hD.le) (by norm_num))
  apply le_of_mul_le_mul_left _ (show 0 < 4*(n*V)^2/a by positivity)
  calc
    _ = (1-2*d)^2*(n*V)^2 := by field_simp
    _ ≤ 2^2*(D*(n^2*w/a*V)) := ht
    _ = _ := by field_simp;norm_num

theorem budget {c D n V d e w b k Q H I : ℝ} (hn : 0 < n) (hv : 0 < V)
    (hw : 0 < w) (hD : 0 < D) (hc : 0 ≤ c) (hd : 0 < 1-2*d)
    (hk : I/2 ≤ k) (hq : 4*Q ≤ (2+11*e)*V)
    (h : n*V/2 ≤ √(k/w*Q+b*(e/w*V)-H/V)*√c+d*(n*V)) (he : c ≤ n^2*w/D*V) :
    I/8*((2+11*e)*V-4*Q)/V + w*H/V^2 ≤
      k*((2+11*e)/4)+b*e-D*(1-2*d)^2/4 := by
  have hr := invert hn hv hw hD hc hd h he
  rw [show w/V*(k/w*Q+b*(e/w*V)-H/V) = k*(Q/V)+b*e-w*H/V^2 by field_simp] at hr
  have hh := mul_le_mul_of_nonneg_right hk
    (div_nonneg (sub_nonneg.mpr hq) hv.le : 0 ≤ ((2+11*e)*V-4*Q)/V)
  rw [sub_div,mul_div_cancel_right₀ _ hv.ne'] at hh
  rw [mul_div_assoc,sub_div,mul_div_cancel_right₀ _ hv.ne']
  rw [mul_div_assoc 4 Q] at hh ⊢
  linarith only [hr,hh]

end Laurel
end Moat
