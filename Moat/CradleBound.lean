module

public import Moat.CradleLift

/-! # The joint one- and two-creation inequality at arbitrary localization weights
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cradle

variable {X I : Type} [Fintype X] [Fintype I] {H : I → X → ℂ}
    {w : I → ℝ} {r e : ℝ}

omit [Fintype I] [Fintype X] in
theorem combine (hr : 1 ≤ r) (he : 0 < e) (he' : e ≤ 1)
    (f v g d m b t : ℝ) (hd : 0 ≤ d) (hm : 0 ≤ m) (hb : 0 ≤ b)
    (ht : t ≤ 2*d + 2*(r*m + b)) :
    r*(f + r*v + m + ((1/e)*d + e*g)) + (t + r^2*v + r*((1/e)*t + e*g)) ≤
    r*f + 2*r^2*v + 2*r*e*g + (6*r^2/e)*(d+m+b) := by
  have hp := zero_lt_one.trans_le hr
  have h₁ : t ≤ 2*r*(d+m+b) := ht.trans (by
    linarith only [le_mul_of_one_le_left hd hr,le_mul_of_one_le_left hb hr])
  have h₂ : 0 ≤ d+m+b := by positivity
  have h₃ : 1 + r*(1/e) ≤ 2*r/e := by
    field_simp
    linarith
  have h₄ : m+(1/e)*d ≤ (1/e)*(d+m+b) := by
    field_simp
    linarith only [hb,mul_le_of_le_one_left hm he']
  have h₅ : r ≤ r^2 := by nlinarith
  simp only [div_eq_mul_inv] at h₃ h₄ ⊢
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1 + r*(1*e⁻¹) by positivity),
    mul_le_mul_of_nonneg_right h₃ (show 0 ≤ 2*r*(d+m+b) by positivity),
    mul_le_mul_of_nonneg_left h₄ hp.le,
    mul_le_mul_of_nonneg_right h₅ (show 0 ≤ (1*e⁻¹)*(d+m+b) by positivity),
    show 0 ≤ r^2*e⁻¹*(d+m+b) by positivity]

def error (H : I → X → ℂ) (w : I → ℝ) (f : I → Wave X) (V : I → I → Wave X) :=
  net w (drift H f) + mid H w V + back H w V

theorem bound (hH : Canon H r) (hr : 1 ≤ r) (hw : ∀ i, 1 ≤ w i)
    (he : 0 < e) (he' : e ≤ 1) (f : I → Wave X) (V : I → I → Wave X) :
    ‖test H f V‖^2 ≤ r*size f + 2*r^2*mass V + 2*r*e*front w V +
      (6*r^2/e)*error H w f V := by
  have hp (i : I) : 0 < w i := zero_lt_one.trans_le (hw i)
  have hr' := (zero_lt_one.trans_le hr).le
  refine (priced hH hr' hw he f V).trans (combine hr he he' _ _ _ _ _ _ _
    (net_nonneg hp _) ?_ ?_ (tail hH hr' hw f V))
  · exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (div_pos (hp i) (hp j)).le (sum_nonneg fun l _ =>
        mul_nonneg (hp l).le (sq_nonneg _))
  · exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (div_pos (hp i) (hp j)).le (net_nonneg hp _)

end Cradle
end Moat
