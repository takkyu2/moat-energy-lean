module

public import Moat.FacetMass

/-! # An explicit power scale separating detector size, curvature and kinetic tails
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Facet

open Moat.Chords Moat.Side Moat.Window Moat.Spectral Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {k l q P : Site L} {t σ d u v D p : ℝ}
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R B : Finset (Site L)}
    {a b e r h : ℝ}
local notation "𝑉" => volume L
set_option exponentiation.threshold 6000
variable {x : ℝ} {j : ℕ}

theorem root (hx : 0 < x) (i : ℕ) : √(x^(2*i)) = x^i := by
  rw [mul_comm,pow_mul,sqrt_sq (by positivity)]

theorem powers (hx : 0 < x) (hx' : x ≤ 1/10^100) :
    Balance (x^404) (x^36) (x^952) (x^1198) (x^1162) := by
  have hu : x ≤ 1 := by linarith
  refine ⟨by positivity,by positivity,?_,?_,root hx 476 |>.trans ?_,
    by positivity,by positivity,?_,by ring⟩
  · linarith only [pow_le_of_le_one hx.le hu (by decide : 36 ≠ 0),hx']
  · have hh : 10000*x^116 ≤ 1 := by
      linarith only [pow_le_of_le_one hx.le hu (by decide : 116 ≠ 0),hx']
    linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ x^288 by positivity)]
  · ring
  change √(x^(2*581)) ≤ (x^36)^2 * √(x^(2*476))
  rw [root hx,root hx,show (x^36)^2*x^476=x^548 by ring]
  exact pow_le_pow_of_le_one hx.le hu (by decide)

theorem length (hx : 0 < x) (hj : 4^j*x^1198 ≤ 12) :
    (j:ℝ)+2 ≤ 2000/x := by
  have hh := log_le_log (by positivity) hj
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at hh
  have h₁ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
  rw [one_div,log_inv] at h₁
  have h₂ : 1 ≤ log 4 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat]
    linarith
  have h₃ := log_le_sub_one_of_pos (by positivity : 0 < 1/x)
  rw [one_div,log_inv] at h₃
  norm_num only [Nat.cast_ofNat] at hh
  rw [show 2000/x = 2000*x⁻¹ by ring]
  linarith only [h₃,hh,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 12),
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) j),show 0 < x⁻¹ by positivity]

end Facet
end Moat
