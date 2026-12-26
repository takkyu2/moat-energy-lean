module

public import Moat.SecondRatio

/-! # The lower Taylor bound for the second logarithm
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Second
open Moat.Contour Moat.Dilute
variable {u : Repulsion} {γ n C x r T : ℝ}
theorem tangent (hx : 0 ≤ x) : 1-x/2 ≤ 1/√(1+x) := by
  let y := √(1+x)
  have hy : 0 < y := sqrt_pos.mpr (by positivity)
  have he : x = y^2-1 := by rw [show y^2 = 1+x from sq_sqrt (by positivity)];ring
  change 1-x/2 ≤ 1/y
  rw [le_div_iff₀ hy,he]
  linarith only [mul_nonneg (sq_nonneg (y-1)) (by positivity : 0 ≤ y+2)]

theorem root (hx : 1 < x) : 1-log x/(2*x) ≤ √x/√(x+log x) := by
  have hp := zero_lt_one.trans hx
  have hl := log_pos hx
  have he : √x/√(x+log x) = 1/√(1+log x/x) := by
    rw [show 1+log x/x = (x+log x)/x by field_simp,Real.sqrt_div (by positivity)]
    field_simp
  rw [he,show log x/(2*x) = log x/x/2 by ring]
  exact tangent (div_nonneg hl.le hp.le)

theorem normal_lower (hγ : 0 < γ) (hn : 0 < n) (hl : 1 < ell n) (hc : 0 < C)
    (hr : 1/(1+C/twiceLog n) ≤ ratio γ u n) :
    1-log (ell n)/(2*ell n)-C/ell n ≤ normalized γ u n := by
  have ht := twice_pos hl
  have hp := zero_lt_one.trans hl
  have he := base_pos hn hl
  have hs := scale_pos hn hl
  have hd := (Ruler.two_sided hl).1
  have h₁ : E₀ n/diluteScale n ≤ 1 := by
    rw [LogTrial.relative_root hn hl,div_le_one (by positivity)]
    exact sqrt_le_sqrt hd
  have h₂ : 1-log (ell n)/(2*ell n) ≤ E₀ n/diluteScale n := by
    rw [LogTrial.relative_root hn hl]; exact root hl
  have h₃ := div_le_div_of_nonneg_left hc.le hp hd
  have h₄ := mul_le_of_le_one_right (by positivity : 0 ≤ C/twiceLog n) h₁
  rw [show normalized γ u n = ratio γ u n * (E₀ n/diluteScale n) by
    rw [normalized,ratio];field_simp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((reciprocal (by positivity)).trans hr) (div_nonneg he.le hs.le))
  linarith only [h₂,h₃,h₄]

end Second
end Moat
