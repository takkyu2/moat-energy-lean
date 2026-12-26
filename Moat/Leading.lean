module

public import Moat.Asymptotic

/-! # Which residual estimates are equivalent to the first and second terms?
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour
namespace Dilute

def normalized (γ : ℝ) (u : Repulsion) (n : ℝ) :=
  phaseI * energy γ u n / (γ * diluteScale n)

def relative (γ : ℝ) (u : Repulsion) (n : ℝ) :=
  (ell n / log (ell n)) * (normalized γ u n - 1)

def sublinear (γ : ℝ) (u : Repulsion) (n : ℝ) := residual γ u n / ell n
def sublog (γ : ℝ) (u : Repulsion) (n : ℝ) := residual γ u n / log (ell n)

variable {γ n : ℝ} {u : Repulsion}

theorem normalized_pos (hγ : 0 < γ) (u : Repulsion) (hn : 0 < n) (hm : n < 1)
    (hl : 1 < ell n) : 0 < normalized γ u n :=
  div_pos (mul_pos phaseI_pos (energy_pos hγ u hn hm)) (mul_pos hγ (scale_pos hn hl))

theorem normalized_sq (hγ : 0 < γ) (u : Repulsion) (hn : 0 < n) (hm : n < 1)
    (hl : 1 < ell n) :
    (1 + log (ell n) / ell n + sublinear γ u n) * normalized γ u n ^ 2 = 1 := by
  have := phaseI_pos
  have := energy_pos hγ u hn hm
  have := zero_lt_one.trans hl
  rw [sublinear,residual,normalized,diluteScale]
  field_simp
  rw [sq_sqrt (by linarith : 0 ≤ ell n)]
  ring

theorem sublinear_eq (hl : 1 < ell n) (γ : ℝ) (u : Repulsion) :
    sublinear γ u n = sublog γ u n * (log (ell n)/ell n) := by
  have := log_pos hl
  rw [sublinear,sublog]
  field_simp

theorem relative_eq (hγ : 0 < γ) (u : Repulsion) (hn : 0 < n) (hm : n < 1)
    (hl : 1 < ell n) :
    relative γ u n * (normalized γ u n + 1) =
      -(1 + sublog γ u n) * normalized γ u n ^ 2 := by
  have h := normalized_sq hγ u hn hm hl
  have h₁ := zero_lt_one.trans hl
  have h₂ := log_pos hl
  rw [sublinear_eq hl] at h
  rw [relative]
  field_simp at h ⊢
  linear_combination h

theorem leading_iff_normalized (γ : ℝ) (u : Repulsion) :
    Spec.Leading γ u ↔ Tendsto (normalized γ u) (𝓝[>] 0) (𝓝 1) := by
  have hi := phaseI_pos
  constructor
  · intro h
    have ht := h.const_mul phaseI
    rw [mul_one_div,div_self hi.ne'] at ht
    exact ht.congr' (Eventually.of_forall fun n => (mul_div_assoc _ _ _).symm)
  · intro h
    refine (h.div_const phaseI).congr' (Eventually.of_forall fun n => ?_)
    dsimp [normalized]
    field_simp

theorem leading_iff (hγ : 0 < γ) (u : Repulsion) :
    Spec.Leading γ u ↔ Tendsto (sublinear γ u) (𝓝[>] 0) (𝓝 0) := by
  rw [leading_iff_normalized]
  constructor
  · intro h
    have hl := (((h.pow 2).inv₀ (by norm_num)).sub_const 1).sub log_ell_div
    norm_num at hl
    refine hl.congr' ?_
    filter_upwards [small] with n hn
    have he := normalized_sq hγ u hn.1 hn.2.1 hn.2.2
    rw [inv_eq_of_mul_eq_one_left he]
    ring
  · intro h
    have hl := (((log_ell_div.const_add 1).add h).inv₀ (by norm_num)).sqrt
    norm_num at hl
    refine hl.congr' ?_
    filter_upwards [small] with n hn
    rw [←sqrt_inv,inv_eq_of_mul_eq_one_right (normalized_sq hγ u hn.1 hn.2.1 hn.2.2),
      sqrt_sq (normalized_pos hγ u hn.1 hn.2.1 hn.2.2).le]

theorem loglog_leading (h : Spec.LogLog γ u) : Spec.Leading γ u := by
  rw [leading_iff_normalized]
  change Tendsto (relative γ u) _ _ at h
  have hl := (h.mul log_ell_div).add_const 1
  rw [mul_zero,zero_add] at hl
  refine hl.congr' ?_
  filter_upwards [small] with n hn
  have he := zero_lt_one.trans hn.2.2
  have := log_pos hn.2.2
  simp only [relative]
  field_simp
  ring

theorem loglog_iff (hγ : 0 < γ) (u : Repulsion) :
    Spec.LogLog γ u ↔ Tendsto (sublog γ u) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · intro h
    have hr := (leading_iff_normalized γ u).mp (loglog_leading h)
    change Tendsto (relative γ u) _ _ at h
    have ht := (((h.mul (hr.add_const 1)).neg).div (hr.pow 2) (by norm_num)).sub_const 1
    norm_num at ht
    refine ht.congr' ?_
    filter_upwards [small] with n hn
    have := normalized_pos hγ u hn.1 hn.2.1 hn.2.2
    rw [relative_eq hγ u hn.1 hn.2.1 hn.2.2]
    field_simp
    ring
  · intro h
    have h₀ : Tendsto (sublinear γ u) (𝓝[>] 0) (𝓝 0) := by
      have hh := h.mul log_ell_div
      rw [mul_zero] at hh
      exact hh.congr' (small.mono fun n hn => (sublinear_eq hn.2.2 γ u).symm)
    have hr := (leading_iff_normalized γ u).mp ((leading_iff hγ u).mpr h₀)
    have ht := (((h.const_add 1).neg).mul (hr.pow 2)).div (hr.add_const 1) (by norm_num)
    change Tendsto (relative γ u) _ _
    rw [show -(1+(0:ℝ))*1^2/(1+1) = -(1/2) by norm_num] at ht
    refine ht.congr' ?_
    filter_upwards [small] with n hn
    have := normalized_pos hγ u hn.1 hn.2.1 hn.2.2
    simp only [Pi.div_apply]
    rw [div_eq_iff (by positivity)]
    exact (relative_eq hγ u hn.1 hn.2.1 hn.2.2).symm

theorem loglog_of_mk (hγ : 0 < γ) (h : Spec.MK1 γ u) : Spec.LogLog γ u :=
  (loglog_iff hγ u).mpr (h.2.div_atTop log_ell_top)

theorem leading_of_mk (hγ : 0 < γ) (h : Spec.MK1 γ u) : Spec.Leading γ u :=
  (leading_iff hγ u).mpr (h.2.div_atTop tendsto_ell)

end Dilute
end Moat
