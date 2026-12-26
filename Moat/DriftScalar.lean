module

public import Moat.DriftScale

/-! # Separating the bounded and singular parts of the reciprocal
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

def clipped (x r : ℝ) := 1 / max r (x^128)
def peak (x r : ℝ) := 1 / r - clipped x r

theorem clipped_eq (h : Small x) (hr : 0 < r) :
    clipped x r = min (1/r) (1/x^128) := by
  have := h.pos
  rcases le_total r (x^128) with hk|hk
  · rw [clipped,max_eq_right hk,min_eq_right (one_div_le_one_div_of_le hr hk)]
  · rw [clipped,max_eq_left hk,min_eq_left (one_div_le_one_div_of_le (by positivity) hk)]

theorem peak_eq (h : Small x) (hr : 0 < r) :
    peak x r = max (1/r - 1/x^128) 0 := by
  rw [peak,clipped_eq h hr]
  rcases le_total (1/r) (1/x^128) with hh|hh
  · rw [min_eq_left hh,sub_self,max_eq_right (sub_nonpos.mpr hh)]
  · rw [min_eq_right hh,max_eq_left (sub_nonneg.mpr hh)]

theorem peak_zero (he : x^128 ≤ r) : peak x r = 0 := by
  rw [peak,clipped,max_eq_left he,sub_self]

theorem clip_diff (h : Small x) (he : |r-t| ≤ x^300) :
    |clipped x r - clipped x t| ≤ x^44 := by
  have hx := h.pos
  have ha := pow_pos hx 128
  have hb : 0 < max r (x^128) := ha.trans_le (le_max_right _ _)
  have hc : 0 < max t (x^128) := ha.trans_le (le_max_right _ _)
  rw [clipped,clipped,div_sub_div _ _ hb.ne' hc.ne',one_mul,mul_one,abs_div,
    abs_of_pos (mul_pos hb hc),abs_sub_comm]
  have hm : |max r (x^128) - max t (x^128)| ≤ x^300 := by
    rw [abs_le] at he ⊢
    rcases le_total r (x^128) with h₁|h₁ <;>
      rcases le_total t (x^128) with h₂|h₂ <;>
      simp only [max_eq_left,max_eq_right,h₁,h₂] <;> constructor <;> linarith
  exact (div_le_div₀ (by positivity) hm (mul_pos ha ha)
    (mul_le_mul (le_max_right r _) (le_max_right t _) ha.le hb.le)).trans_eq (by field_simp)

theorem peak_diff (h : Small x) (ht : 0 < t) (he : |r-t| ≤ x^24*t) :
    0 < r ∧ |peak x r - peak x t| ≤ x^23 * (1/t) := by
  have hx := h.pos
  have hv : 2 * x^24 ≤ 1 := by simpa using h.drop (C := 2) (i := 0) (j := 24)
  have hu : t ≤ 2*r := by nlinarith [(abs_le.mp he).1]
  have hr : 0 < r := by linarith
  have hw : |1/r - 1/t| ≤ x^23 * (1/t) := by
    rw [div_sub_div _ _ hr.ne' ht.ne',one_mul,mul_one,abs_div,
      abs_of_pos (mul_pos hr ht),abs_sub_comm]
    refine (div_le_div_of_nonneg_right he (by positivity : 0 ≤ r*t)).trans ?_
    field_simp
    nlinarith [h.size]
  refine ⟨hr,?_⟩
  rw [peak_eq h hr,peak_eq h ht,abs_le]
  rw [abs_le] at hw
  rcases le_total (1/r - 1/x^128) 0 with h₁|h₁ <;>
    rcases le_total (1/t - 1/x^128) 0 with h₂|h₂ <;>
    simp only [max_eq_left,max_eq_right,h₁,h₂] <;> constructor <;> linarith

end Drift
end Moat
