module

public import Moat.BoughFrame
public import Moat.ShellProfile

/-! # Room for the full logarithmic mass after both endpoint cuts
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bough
open Ruler LogShell
variable {N L R : ℕ} {x y β Z M : ℝ} {s : Ruler.Base N x y}
local notation "𝒘" => (x^800/y)
local notation "𝒕" => ((1+x)*x^800)
local notation "𝒏" => (x^1600)
local notation "𝒂" => (1/y^10)
local notation "𝑯" => (𝒘*y^40)
local notation "𝝆" => (𝒘*y^70)
local notation "𝒉" => (𝒘*y^500)
local notation "𝑫" => (1/y^60)
local notation "𝑪" => (y^20)
local notation "𝜺" => (1/y^4)
local notation "𝜼" => (1/y)
local notation "𝒖" => (x^20)
local notation "𝒓" => (LogShell.ratio y)
local notation "𝑬" => (𝒕^2*𝒘^3)
local notation "𝑮" => (𝒕^4*𝒘)
set_option exponentiation.threshold 5000
set_option maxHeartbeats 800000
variable (s)
include s

theorem minimum : 4*π ≤ 𝒓^4*y^2 := by
  have hg := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (ratio_ge s.one) 4
  have hm : 4*π ≤ (1/16:ℝ)*y^2 := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by norm_num : (0:ℝ) < 16)]
    linarith only [s.large,pi_lt_four,le_self_pow₀ s.one (by decide : (2:ℕ) ≠ 0)]
  exact hm.trans (mul_le_mul_of_nonneg_right (by norm_num at hg;exact hg) (sq_nonneg _))

theorem log_slice : 1120*log y+16 ≤ y/2 := by
  have hp := s.pos
  have hs : 5000 ≤ √y := Real.le_sqrt_of_sq_le (by linarith only [s.large])
  have h := log_le_sub_one_of_pos (sqrt_pos.mpr hp)
  rw [log_sqrt hp.le] at h
  linarith only [h,hs,sq_sqrt hp.le,mul_nonneg (sub_nonneg.mpr hs) (sqrt_nonneg y)]

theorem room (ht : |𝒕^2/𝒘^2/2-log (1/𝒘)| ≤ 1) :
    𝒓*y^2 ≤ 2*log (𝑫/(4*𝒉)) := by
  have hp := s.pos
  have hw := s.width.pos
  have he : log (𝑫/(4*𝒉)) = log (1/𝒘)-560*log y-log 4 := by
    rw [log_div (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity),log_mul hw.ne' (by positivity)]
    simp only [one_div,log_inv,log_pow]
    push_cast
    ring
  have hr : 𝒓*y^2 ≤ y^2-y/2 := by
    rw [ratio]
    field_simp
    linarith only [s.one]
  have hv : y^2 ≤ 𝒕^2/𝒘^2 := by
    rw [←div_pow,show 𝒕/𝒘 = (1+x)*y by have := s.xpos;field_simp]
    exact pow_le_pow_left₀ hp.le (le_mul_of_one_le_left hp.le
      (le_add_of_nonneg_right s.xpos.le)) _
  rw [he]
  linarith only [hr,hv,(abs_le.mp ht).2,log_slice s,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

end Bough
end Moat
