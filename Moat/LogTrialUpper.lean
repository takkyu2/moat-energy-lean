module

public import Moat.LogTrialPrice

/-! # A uniform hard and finite upper bound at the additive energy scale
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

def priceError (Z P C : ℝ) := upperCost C + rounding Z P * (1/phaseI + upperCost C)
def fixedError (Z P C : ℝ) := 2*(2*log P)*priceError Z P C

theorem Fixed.rounding_pos (c : Fixed b Z P C) : 0 < rounding Z P := by
  have := c.reserve_pos
  have := c.log_pos
  unfold rounding; positivity

theorem Fixed.upper_pos (c : Fixed b Z P C) : 0 < upperCost C := by
  have := c.posC
  unfold upperCost fee; positivity

theorem Fixed.error_pos (c : Fixed b Z P C) : 0 < priceError Z P C := by
  have := c.rounding_pos
  have := c.upper_pos
  have := phaseI_pos
  unfold priceError; positivity

theorem Fixed.fixed_pos (c : Fixed b Z P C) : 0 < fixedError Z P C :=
  mul_pos (mul_pos (by norm_num) c.log_pos) c.error_pos

namespace Steps
variable (s : Steps b Z P C n N)
include s

theorem rounded (u : Repulsion) :
    reduced u n ≤ E₀ n * (1/phaseI + priceError Z P C/N) := by
  have hi := phaseI_pos
  have hr := s.rounding_pos
  have hd := s.upper_pos
  have hn := s.posN
  have ht : 0 < allowance (upperCost C) N := by unfold allowance; positivity
  refine (s.energy u).trans ((mul_le_mul_of_nonneg_right s.compare ht.le).trans ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ s.base.le
  rw [allowance,priceError]
  have hu := div_le_self hd.le (by linarith only [s.two] : (1:ℝ) ≤ N)
  have he := mul_le_mul_of_nonneg_left hu (div_nonneg hr.le hn.le)
  linear_combination he

theorem upper_bound (u : Repulsion) :
    reduced u n ≤ E₀ n * (1/phaseI + fixedError Z P C/twiceLog n) := by
  have hn := s.posN
  have ht := Dilute.twice_pos s.log_n
  refine (s.rounded u).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) s.base.le)
  rw [fixedError,div_le_div_iff₀ hn ht]
  linarith only [mul_le_mul_of_nonneg_left s.half s.error_pos.le]

end Steps

theorem upper :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in 𝓝[>] (0:ℝ), ∀ u : Repulsion,
      reduced u n ≤ E₀ n * (1/phaseI + C/twiceLog n) := by
  obtain ⟨b,Z,P,C,c⟩ := choose
  refine ⟨fixedError Z P C,c.fixed_pos,?_⟩
  filter_upwards [c.round] with n hn
  obtain ⟨N,s⟩ := hn
  exact s.upper_bound

end LogTrial
end Moat
