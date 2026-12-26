module

public import Moat.LogTrialUpper
public import Moat.LogLogSpec
public import Moat.Leading

/-! # Uniform scalar comparison of the two dilute scales
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace LogTrial

open Moat.Duet Moat.Contour
variable {B R N : ℕ} [NeZero B] {Q : Site B} {f : Site B → ℝ} {T : Kernel B}
    {Z C P L t w n a b d g y x v : ℝ}

theorem reciprocal_root (hx : 0 ≤ x) : 1/√(1+x) ≤ 1-x/2+x^2 := by
  let y := √(1+x)
  have hy : 1 ≤ y := Real.one_le_sqrt.mpr (by linarith)
  have he : x = y^2-1 := by rw [show y^2 = 1+x from sq_sqrt (by linarith)]; ring
  change 1/y ≤ _
  rw [div_le_iff₀ (zero_lt_one.trans_le hy)]
  conv_rhs => rw [he]
  have hm : 0 ≤ y^3 + 2*y^2 + y/2 - 1 := by
    linarith only [one_le_pow₀ hy (n:=3),sq_nonneg y,hy]
  linarith only [mul_nonneg (sq_nonneg (y-1)) hm]

theorem root_cost (hx : 1 < x) :
    √x/√(x+log x) ≤ 1 - log x/(2*x) + 4/x := by
  have hp := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have he : √x/√(x+log x) = 1/√(1+log x/x) := by
    rw [show 1+log x/x = (x+log x)/x by field_simp,Real.sqrt_div (by positivity)]
    field_simp
  have hlog : log x ≤ 2*√x := by
    have hf := log_le_sub_one_of_pos (sqrt_pos.mpr hp)
    rw [log_sqrt hp.le] at hf
    linarith
  have hs := pow_le_pow_left₀ hl.le hlog 2
  rw [mul_pow,sq_sqrt hp.le] at hs
  rw [he]
  refine (reciprocal_root (div_nonneg hl.le hp.le)).trans ?_
  rw [div_pow]
  field_simp
  linarith only [hs]

theorem relative_root (hn : 0 < n) (hl : 1 < ell n) :
    E₀ n / diluteScale n = √(ell n)/√(twiceLog n) := by
  have := Dilute.twice_pos hl
  have := zero_lt_one.trans hl
  rw [E₀,diluteScale]
  field_simp

end LogTrial
end Moat
