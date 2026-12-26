module

public import Moat.RulerNormalize
public import Moat.Ascent

/-! # The density and the corrected logarithm realize the required separation
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Ruler
variable {L N : ℕ} {a x y : ℝ}
local notation "𝑰" => Contour.phaseI
local notation "𝒆" => (y^(-8:ℤ))
local notation "𝜀" => (32*𝒆+y^(-4:ℤ))
local notation "𝒏" => x^1600
local notation "𝒘" => (x^800/y)
local notation "𝑹" => (𝒏*volume L)
local notation "𝒦" => (𝑰/2+buffer a/y^2)
set_option exponentiation.threshold 6000
theorem root_exists {n : ℝ} (hn : 0 < n) : ∃ x : ℝ, 0 < x ∧ x^1600 = n := by
  let x := exp (log n/1600)
  have hx : 0 < x := exp_pos _
  have hh : log (x^1600) = log n := by
    rw [log_pow,show log x = log n/1600 by exact log_exp _]
    push_cast
    ring
  exact ⟨x,hx,by rw [← exp_log (by positivity : 0 < x^1600),hh,exp_log hn]⟩

theorem log_id (x : ℝ) : ell (x^1600) = -1600*log x := by
  rw [ell,one_div,log_inv,log_pow]
  push_cast
  ring

theorem two_sided {n : ℝ} (hl : 1 < ell n) :
    ell n ≤ twiceLog n ∧ twiceLog n ≤ 2*ell n := by
  unfold twiceLog
  exact ⟨le_add_of_nonneg_right (log_pos hl).le,by
    linarith only [log_le_sub_one_of_pos (zero_lt_one.trans hl)]⟩

theorem close_log (hx : 0 < x) (hy : 0 < y) (hl : 1 < ell 𝒏)
    (ht : y^2 = twiceLog 𝒏) : log (1/𝒘) ≤ y^2/2+1 := by
  have hp := zero_lt_one.trans hl
  have h₁ := (two_sided hl).2
  have h₂ := Real.log_le_log (pow_pos hy 2) (ht.le.trans h₁)
  rw [log_pow,log_mul (by norm_num) hp.ne'] at h₂
  push_cast at h₂
  rw [one_div,log_inv,log_div (by positivity) hy.ne',log_pow]
  push_cast
  unfold twiceLog at ht
  linarith only [ht,h₂,log_id x,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem separated (hx : 0 < x) (hy : 10^200 ≤ y) (hl : 1 < ell 𝒏)
    (ht : y^2 = twiceLog 𝒏) : x*y^depth ≤ 1 ∧ -log x ≤ y^2 := by
  have hp : 0 < y := lt_of_lt_of_le (by norm_num : (0:ℝ) < 10^200) hy
  obtain ⟨h₁,h₂⟩ := two_sided hl
  constructor
  · rw [←log_le_log_iff (by positivity) one_pos,log_one,log_mul hx.ne' (by positivity),log_pow]
    have hh : 3200*(depth:ℝ) ≤ y := le_trans (by norm_num [depth]) hy
    have h₃ := mul_le_mul_of_nonneg_right hh hp.le
    have h₄ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) (Nat.cast_nonneg (α:=ℝ) depth)
    linarith only [ht,h₂,log_id x,h₃,h₄,Nat.cast_nonneg (α:=ℝ) depth]
  linarith only [ht,h₁,log_id x,hl]

theorem scale_id (hx : 0 < x) (hy : 0 < y) (ht : y^2 = twiceLog 𝒏) :
    E₀ 𝒏 = 𝒏^2*𝒘 := by
  rw [E₀,←ht,sqrt_sq hy.le,←rpow_natCast_mul hx.le]
  rw [show ((1600:ℕ):ℝ)*(5/2:ℝ) = ((4000:ℕ):ℝ) by norm_num,rpow_natCast]
  ring

end Ruler
end Moat
