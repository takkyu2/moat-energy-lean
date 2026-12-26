module

public import Moat.DriftScale

/-! # Uniform size of the fixed diagonal resolvent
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

theorem Small.error (h : Small x) (hq : q ∈ curve) (hj : x ≤ J q)
    (ha : 0 < a) (hb : a ≤ x^100) :
    |Melt.reduced q a - R q| ≤ x^96 := by
  have hx := h.pos
  refine (Melt.bound hq (hx.trans_le hj) ha (hb.trans (h.cap _))).trans ?_
  refine (mul_le_mul (div_le_div₀ (show 0 ≤ 1/x by positivity) h.rate (pow_pos hx 3)
    (pow_le_pow_left₀ hx.le hj 3)) hb ha.le (by positivity)).trans_eq ?_
  field_simp

theorem Small.angular (h : Small x) (hj : x ≤ J q) :
    1 + |log (J q)| ≤ 1/x := by
  have hx := h.pos
  have hp := hx.trans_le hj
  rw [abs_of_nonpos (log_nonpos hp.le (J_le q))]
  have he := log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [log_inv] at he
  linarith [log_le_log hx hj,one_div x]

theorem Small.logrow (h : Small x) (hj : x ≤ J q) (ha : x^805 ≤ a) :
    log (1/a)/(π*J q) ≤ 805/x^2 := by
  have hx := h.pos
  have he := log_le_log (pow_pos hx _) ha
  rw [log_pow] at he
  have hu := log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [log_inv] at hu
  have hj' : x ≤ π*J q := hj.trans (le_mul_of_one_le_left (hx.trans_le hj).le
    (by linarith [pi_gt_three]))
  rw [one_div,log_inv]
  refine (div_le_div₀ (show 0 ≤ 805/x by positivity) (show -log a ≤ 805/x by
    rw [div_eq_mul_inv];norm_num at he; linarith) hx hj').trans_eq ?_
  field_simp

theorem Small.green (h : Small x) (hq : q ∈ curve) (hj : x ≤ J q)
    (ha : x^805 ≤ a) (hb : a ≤ x^100) : Melt.normalized q a ≤ 1/x^4 := by
  have hx := h.pos
  have he := le_of_abs_le (h.error hq hj ((pow_pos hx _).trans_le ha) hb)
  have h₀ := (le_abs_self (R q)).trans (finite_bound q hq (hx.trans_le hj))
  have h₁ := h₀.trans (div_le_div₀ (show 0 ≤ 1/x*(1/x) by positivity) (mul_le_mul h.residual (h.angular hj)
    (by positivity) (by positivity)) hx hj)
  have h₂ := h.logrow hj ha
  unfold Melt.reduced at he
  have hn : 1/x*(1/x)/x + 805/x^2 + 1 ≤ 1/x^4 := by
    field_simp
    have hm := h.mono (i := 1) (j := 4)
    have hk := h.mono (i := 1) (j := 2)
    norm_num at hm hk
    linarith [h.size]
  linarith [h.cap 96]

end Drift
end Moat
