module

public import Moat.CanopyScales

/-! # Second-order match between the corrected root and the radial cutoff
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Canopy
open Contour Dilute Ruler
variable {x y v n β Z C M ε : ℝ} {d : Momentum → ℝ} {u : Repulsion}
local notation "𝑰" => Contour.phaseI
local notation "𝓵" => 𝓝[>] (0:ℝ)
set_option exponentiation.threshold 5000
set_option maxHeartbeats 800000
theorem ell_power (hn : 0 < n) : ell n = -1600*log (X n) := by
  exact (congrArg ell (root hn).symm).trans (log_id _)

theorem log_width (hn : 0 < n) (hy : 0 < Y n) :
    log (1/W n) = ell n/2 + log (Y n) := by
  have hx := positive n
  rw [W,one_div,log_inv,log_div (by positivity) hy.ne',log_pow,ell_power hn]
  push_cast
  ring

theorem identity (hn : 0 < n) (hl : 1 < ell n) :
    S n^2/W n^2/2-log (1/W n) =
      (2+X n)*(X n*Y n^2)/2 - log (1+log (ell n)/ell n)/2 := by
  have hx := positive n
  have he := zero_lt_one.trans hl
  have hy : 0 < Y n := sqrt_pos.mpr (twice_pos hl)
  have hh : Y n^2 = twiceLog n := sq_sqrt (twice_pos hl).le
  have hs : S n/W n = (1+X n)*Y n := by rw [S,W];field_simp
  have hr : 1+log (ell n)/ell n = Y n^2/ell n := by rw [hh,twiceLog];field_simp
  rw [← div_pow,hs,log_width hn hy,hr,log_div (by positivity) he.ne',log_pow]
  push_cast
  unfold twiceLog at hh
  linarith only [hh]

theorem clock : Tendsto (fun n => S n^2/W n^2/2-log (1/W n)) 𝓵 (𝓝 0) := by
  have h₀ : Tendsto (fun n => X n*Y n^2) 𝓵 (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (positive n).le (sq_nonneg _))
      (base.mono fun _ s => (s.axis.mul (s.log_base.pow 2)).le (Bough.tax s)) vanish
  have h₁ := ((zero.const_add 2).mul h₀).div_const 2
  have h₂ := ((log_ell_div.const_add 1).log (by norm_num)).div_const 2
  have h := h₁.sub h₂
  simp only [mul_zero,add_zero,log_one,zero_div,sub_zero] at h
  exact h.congr' (Dilute.small.mono fun _ hn => (identity hn.1 hn.2.2).symm)

theorem weighted : Tendsto (fun n => |log (1/W n)| * F n) 𝓵 (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ vanish
  · exact Eventually.of_forall fun n => mul_nonneg (abs_nonneg _) (one_div_nonneg.mpr
      (by exact pow_nonneg (sqrt_nonneg _) _))
  filter_upwards [Dilute.small,base] with n hn s
  have hl : 1 < ell (X n^1600) := by rw [root hn.1];exact hn.2.2
  have he : Y n^2 = twiceLog (X n^1600) := by rw [root hn.1];exact sq_sqrt (twice_pos hn.2.2).le
  have hh := close_log s.xpos s.pos hl he
  have ht : 0 ≤ log (1/W n) := log_nonneg ((one_le_div s.width.pos).mpr (s.width.le s.unit))
  rw [abs_of_nonneg ht]
  exact (mul_le_mul_of_nonneg_right hh (Bough.trim s).pos.le).trans
    (((((s.log_base.pow 2).div (s.C 2)).add s.unit).mul (Bough.trim s)).le (Bough.tax s))

end Canopy
end Moat
