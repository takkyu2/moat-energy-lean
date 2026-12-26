module

public import Moat.RulerLimit
public import Moat.LogTrialResult

/-! # A lower estimate for the energy ratio and an upper estimate for its residual
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Second
open Moat.Contour Moat.Dilute
variable {u : Repulsion} {γ n C x r T : ℝ}
theorem reciprocal (hx : 0 ≤ x) : 1-x ≤ 1/(1+x) := by
  rw [le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg x]

theorem ratio_bound (hγ : 0 < γ) (hn : 0 < n) (hl : 1 < ell n) (hc : 0 < C)
    (h : E₀ n/(phaseI+C/twiceLog n) ≤ reduced u n) :
    1/(1+(C/phaseI)/twiceLog n) ≤ ratio γ u n := by
  have hi := phaseI_pos
  have ht := twice_pos hl
  have he := base_pos hn hl
  rw [ratio,energy,le_div_iff₀ (by positivity)]
  refine le_trans (b:=phaseI*(γ*(E₀ n/(phaseI+C/twiceLog n)))) (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hγ.le) hi.le)
  field_simp

theorem residual_bound (hγ : 0 < γ) (hn : 0 < n) (hn' : n < 1) (hl : 1 < ell n)
    (hc : 0 < C) (hr : 1/(1+C/twiceLog n) ≤ ratio γ u n) :
    residual γ u n ≤ 2*C+C^2 := by
  have hi := ratio_pos hγ u hn hn' hl
  have ht := twice_pos hl
  have hs := hl.trans_le (Ruler.two_sided hl).1
  have hh := (div_le_iff₀ (by positivity : 0 < 1+C/twiceLog n)).mp hr
  have hh' := pow_le_pow_left₀ zero_le_one hh 2
  rw [one_pow,mul_pow] at hh'
  have hm : 1+residual γ u n/twiceLog n ≤ (1+C/twiceLog n)^2 := by
    apply le_of_mul_le_mul_right _ (pow_pos hi 2)
    rw [scaled_residual hγ u hn hn' hl,mul_comm]
    exact hh'
  have he := mul_le_mul_of_nonneg_right hm ht.le
  rw [add_mul,one_mul,div_mul_cancel₀ _ ht.ne'] at he
  have hq : (1+C/twiceLog n)^2*twiceLog n = twiceLog n+2*C+C^2/twiceLog n := by
    field_simp
    ring
  rw [hq] at he
  linarith only [he,div_le_self (sq_nonneg C) hs.le]

theorem additive_bound (hn : 0 < n) (hl : 1 < ell n) (hc : 0 < C)
    (h : E₀ n/(phaseI+C/twiceLog n) ≤ reduced u n) :
    E₀ n/phaseI-C/phaseI^2*E₁ n ≤ reduced u n := by
  have hi := phaseI_pos
  have ht := twice_pos hl
  have he := base_pos hn hl
  have hd := reciprocal (by positivity : 0 ≤ (C/phaseI)/twiceLog n)
  refine le_trans ?_ h
  calc
    _ = E₀ n/phaseI*(1-(C/phaseI)/twiceLog n) := by rw [E₁];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (div_nonneg he.le hi.le)
    _ = _ := by field_simp

end Second
end Moat
