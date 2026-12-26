module

public import Moat.FiniteIntegrals

/-! # Mixed differences at a displaced contour root
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Drift

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ
open LZ.Mid
variable {x a b r t : ℝ} {p q k : Momentum}
set_option exponentiation.threshold 5000

theorem g_lipschitz (p k : Momentum) : |g p - g k| ≤ 2 * ‖p-k‖ := by
  rw [show g p - g k = (cos p.1 - cos k.1) + (cos p.2 - cos k.2) by unfold g;ring]
  refine (abs_add_le _ _).trans ?_
  rw [two_mul]
  exact add_le_add ((abs_cos_sub_cos_le _ _).trans (dx_le (p-k)))
    ((abs_cos_sub_cos_le _ _).trans (dy_le (p-k)))

theorem cos_mixed (a v u : ℝ) :
    |cos (a+v+u) - cos (a+v) - -sin a*u| ≤ u^2 + |v| * |u| := by
  have he := cos_taylor (a+v+u) (a+v)
  rw [add_sub_cancel_left] at he
  have hu := abs_sin_sub_sin_le (a+v) a
  rw [add_sub_cancel_left] at hu
  have hb := mul_le_mul_of_nonneg_right hu (abs_nonneg u)
  rw [←abs_mul] at hb
  rw [abs_le] at he hb ⊢
  constructor <;> linarith

theorem g_mixed (c v u : Momentum) :
    |g (c+v+u) - g (c+v) - linear c u| ≤ 2 * (‖u‖ + ‖v‖) * ‖u‖ := by
  have h₁ := (cos_mixed c.1 v.1 u.1).trans (add_le_add
    (show u.1^2 ≤ ‖u‖^2 by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (dx_le u) 2)
    (mul_le_mul (dx_le v) (dx_le u) (abs_nonneg _) (norm_nonneg _)))
  have h₂ := (cos_mixed c.2 v.2 u.2).trans (add_le_add
    (show u.2^2 ≤ ‖u‖^2 by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (dy_le u) 2)
    (mul_le_mul (dy_le v) (dy_le u) (abs_nonneg _) (norm_nonneg _)))
  simp only [abs_le,g,linear,Prod.fst_add,Prod.snd_add] at h₁ h₂ ⊢
  constructor <;> linarith

theorem gradient_diff (c v u : Momentum) :
    |g (c+v+u) - g (c+v) - (g (c+u) - g c)| ≤
      2 * (2*‖u‖ + ‖v‖) * ‖u‖ := by
  have hm := g_mixed c v u
  have h₀ := g_mixed c 0 u
  simp only [add_zero,norm_zero,abs_le] at hm h₀ ⊢
  constructor <;> linarith

theorem translated_zero {c v : Momentum} (hc : g c = 0) (hv : g (c+v) = 0) (u : Momentum) :
    |g (c+v+u) - g (c+u)| ≤ 6 * ‖v‖ * ‖u‖ := by
  rcases le_total ‖u‖ ‖v‖ with h|h
  · have he := gradient_diff c v u
    rw [hv,hc,sub_zero,sub_zero] at he
    exact he.trans (by nlinarith [mul_le_mul_of_nonneg_right h (norm_nonneg u)])
  · have he := gradient_diff c u v
    rw [show c+u+v = c+v+u by abel,hv,hc,sub_zero,sub_zero] at he
    exact he.trans (by nlinarith [mul_le_mul_of_nonneg_right h (norm_nonneg v)])

end Drift
end Moat
