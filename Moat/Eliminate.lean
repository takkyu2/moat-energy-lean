module

public import Moat.Mid
public import Mathlib.Tactic.GCongr

/-! # Eliminating the second momentum component in the two-particle resolvent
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

/-- The residual factor may become small near the other periodic representative. -/
def factor (q k : Momentum) := 1 + (A q - a q) * (A q - X q k)

theorem polynomial (hq : q ∈ curve) (k : Momentum) :
    A q * ((1-A q*X q k)^2 - B q^2) + a q * B q ^ 2 * (1-X q k^2) =
      (a q-X q k)*factor q k := by
  have hb : B q^2 = 1-a q*A q := by linarith [product hq,b_circle q]
  rw [hb,factor]
  linear_combination (A q * X q k ^ 2 - X q k) * a_circle q

theorem eliminate (hq : q ∈ curve) (k : Momentum) :
    a q * (a q-X q k) * factor q k =
      a q*A q*(-horizontal q k)*(1-A q*X q k+B q*Y q k) +
        B q^2 * vertical q k * (a q*U q k-b q*V q k) := by
  rw [mul_assoc,←polynomial hq]
  have hx : 1-X q k^2 = U q k^2 := by linarith [x_circle q k]
  rw [hx,horizontal,vertical]
  linear_combination (a q*A q*B q^2) * y_circle q k -
    (B q^2 * V q k^2) * product hq

theorem factor_bound (hq : q ∈ curve) (h : a q ≤ A q ∨ 0 ≤ X q k) :
    1/2 ≤ factor q k := by
  rw [factor]
  have ha := a_nonneg hq
  have hA := A_nonneg hq
  rcases le_total (a q) (A q) with he|he
  · have h₁ := (abs_le.mp (X_le q k)).2
    nlinarith [sq_nonneg (A q-1/2),mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr h₁),
      mul_nonneg ha (sub_nonneg.mpr (A_le q))]
  · rcases h with h|h
    · rw [le_antisymm h he]
      norm_num
    · nlinarith [sq_nonneg (A q-1/2),mul_nonneg (sub_nonneg.mpr he) h,
        mul_nonneg hA (sub_nonneg.mpr (a_le q))]

theorem horizontal_le (hq : q ∈ curve) (k : Momentum) :
    |1-A q*X q k+B q*Y q k| ≤ 3 := by
  have ha := A_nonneg hq
  have hb : 0 ≤ B q := by linarith [B_ge hq]
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_sub _ _) _).trans
  rw [abs_one,abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  linarith [(mul_le_of_le_one_right ha (X_le q k)).trans (A_le q),
    (mul_le_of_le_one_right hb (Y_le q k)).trans (B_le q)]

theorem vertical_le (hq : q ∈ curve) (k : Momentum) :
    |a q*U q k-b q*V q k| ≤ a q + |b q| := by
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (a_nonneg hq)]
  exact add_le_add (mul_le_of_le_one_right (a_nonneg hq) (U_le q k))
    (mul_le_of_le_one_right (abs_nonneg _) (V_le q k))

theorem eliminated_bound (hq : q ∈ curve) (hs : radius q k ≤ s)
    (he : a q ≤ A q ∨ 0 ≤ X q k) :
    a q * |a q-X q k| / 2 ≤ (4*a q + |b q|)*s := by
  have hp := (radius_nonneg q k).trans hs
  have ha := a_nonneg hq
  have hA := A_nonneg hq
  have hb : 0 ≤ B q := by linarith [B_ge hq]
  have hd := factor_bound hq he
  calc
    _ ≤ a q * |a q-X q k| * factor q k := by
      rw [div_eq_mul_one_div]
      gcongr
    _ = |a q * (a q-X q k) * factor q k| := by
      rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg (by linarith : 0 ≤ factor q k)]
    _ ≤ _ := by
      rw [eliminate hq]
      apply (abs_add_le _ _).trans
      simp only [abs_mul,abs_neg,abs_sq,abs_of_nonneg ha,abs_of_nonneg hA]
      calc
        _ ≤ a q*1*s*3 + 1*s*(a q+|b q|) := by
          have h₁ := (legs hs).1
          have h₂ := (legs hs).2
          have h₃ := A_le q
          have h₄ := horizontal_le hq k
          have h₅ := pow_le_one₀ hb (B_le q) (n := 2)
          have h₆ := vertical_le hq k
          gcongr
        _ = _ := by ring

theorem small_a (hq : q ∈ curve) (h : a q ≤ A q) :
    1/2 ≤ A q ∧ a q ≤ |b q| := by
  have ha := a_nonneg hq
  have hh := product hq
  constructor
  · nlinarith [a_circle q,pow_le_pow_left₀ ha h 2]
  · nlinarith [sq_abs (b q),abs_nonneg (b q),mul_nonneg ha (sub_nonneg.mpr h)]

theorem small_A (hq : q ∈ curve) (h : A q ≤ a q) :
    1/2 ≤ a q ∧ |b q| ≤ a q := by
  have ha := A_nonneg hq
  have hh := product hq
  constructor
  · nlinarith [a_circle q,pow_le_pow_left₀ ha h 2]
  · nlinarith [sq_abs (b q),abs_nonneg (b q),mul_nonneg (a_nonneg hq) (sub_nonneg.mpr h)]

theorem x_first (hq : q ∈ curve) (hj : 0 < J q) (hs : radius q k ≤ s)
    (hh : a q ≤ A q) :
    |b q| * |a q-X q k| ≤ 10*s := by
  have hp := (radius_nonneg q k).trans hs
  have he := eliminated_bound hq hs (Or.inl hh)
  have ha := a_pos hq hj
  have hl : |b q| * (4*a q+|b q|) ≤ 5*a q := by
    nlinarith [a_le q,A_le q,b_le q,product hq,sq_abs (b q)]
  apply le_of_mul_le_mul_left _ ha
  linarith [mul_le_mul_of_nonneg_left he (abs_nonneg (b q)),mul_le_mul_of_nonneg_right hl hp]

theorem x_second (hq : q ∈ curve) (hs : radius q k ≤ s)
    (hh : A q ≤ a q) (hx : 0 ≤ X q k) :
    |a q-X q k| ≤ 10*s := by
  obtain ⟨ha,hb⟩ := small_A hq hh
  have hp := (radius_nonneg q k).trans hs
  have he := eliminated_bound hq hs (Or.inr hx)
  apply le_of_mul_le_mul_left _ (by linarith : 0 < a q)
  nlinarith

theorem other_representative (hq : q ∈ curve) (hj : 0 < J q) (hs : radius q k ≤ s)
    (hh : A q ≤ a q) (hx : X q k < 0) :
    A q ≤ 4*s ∧ tiny q < s := by
  have hp := (radius_nonneg q k).trans hs
  have ha := A_nonneg hq
  have hl := (abs_le.mp (legs hs).1).1
  unfold horizontal at hl
  have hb : 0 ≤ B q := by linarith [B_ge hq]
  have hu := mul_le_of_le_one_right hb (abs_le.mp (Y_le q k)).2
  have hd : 1-B q ≤ s := by nlinarith
  have hd' : b q ^ 2 ≤ 2*s := by nlinarith [b_circle q,sq_nonneg (B q-1)]
  have hA : A q ≤ 4*s := by
    nlinarith [(small_A hq hh).1,product hq]
  have he : 0 < s := by linarith [A_pos hq hj]
  refine ⟨hA,?_⟩
  rw [tiny,div_lt_iff₀ areaC_pos]
  have hc := pow_le_pow_left₀ (show 0 ≤ J q from abs_nonneg _) (J_comp hq).2 2
  rw [mul_pow,sq_abs] at hc
  nlinarith [areaC_large]

end Mid
end LZ
end Moat
