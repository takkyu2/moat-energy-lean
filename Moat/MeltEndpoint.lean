module

public import Moat.FiniteIntegrals

/-! # The explicit endpoint terms in the massive finite part
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Melt

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ

variable {a s : ℝ} {q : Momentum}

def enclosure (q : Momentum) (a : ℝ) :=
  -(MeasureTheory.volume.real zone / 64) * (a^2/(64+a^2)) +
    2*π/J q * (log (1+a^2/64) + a^2/(64+a^2))

def cap := MeasureTheory.volume.real zone / 64 + 4 * π
def rate := (cap + 8*areaC^2*π)/(2*π)^2

theorem cap_pos : 0 < cap := by
  have hh : 0 ≤ MeasureTheory.volume.real zone := measureReal_nonneg
  unfold cap
  positivity

theorem rate_pos : 0 < rate := by
  have := cap_pos
  unfold rate
  positivity

theorem enclosure_bound (hj : 0 < J q) (a : ℝ) :
    |enclosure q a| ≤ cap * a^2/(J q)^3 := by
  have h₁ : 0 ≤ MeasureTheory.volume.real zone := measureReal_nonneg
  have hx := J_le q
  have h₂ : 0 ≤ log (1+a^2/64) := log_nonneg (by nlinarith [sq_nonneg a])
  have h₃ : log (1+a^2/64) ≤ a^2 := by
    linarith [log_le_sub_one_of_pos (show 0 < 1+a^2/64 by positivity),sq_nonneg a]
  have h₄ : a^2/(64+a^2) ≤ a^2 := div_le_self (sq_nonneg _) (by nlinarith)
  rw [enclosure]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_neg,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ MeasureTheory.volume.real zone / 64))
    (mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) (by positivity : 0 ≤ 2*π/J q))).trans ?_
  have hu := pow_le_one₀ hj.le hx (n := 3)
  have hv := pow_le_one₀ hj.le hx (n := 2)
  unfold cap
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg h₁ (sq_nonneg a)),
    mul_le_mul_of_nonneg_left hv (mul_nonneg pi_pos.le (sq_nonneg a))]

end Melt
end Moat
