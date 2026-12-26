module

public import Moat.LogTrialInsert

/-! # Placing the variational price on the two-logarithm energy scale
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

def rounding (Z P : ℝ) := 127 + 128*(reserve Z + 2*log P)

namespace Steps
variable (s : Steps b Z P C n N)
include s

theorem base : 0 < E₀ n := Dilute.base_pos s.density s.log_n

theorem budget_pos : 0 < reserve Z + 2*log P := add_pos s.reserve_pos s.log_pos

theorem relative_width :
    √(twiceLog n) / √(N*(2*log P)) ≤ 1 + (reserve Z + 2*log P)/N := by
  have hN := s.posN
  have hl := s.log_pos
  have hd := s.budget_pos
  have hn := Dilute.twice_pos s.log_n
  have hw := s.width_pos
  have h₀ : twiceLog n ≤ N*(2*log P)*(1+(reserve Z + 2*log P)/N) := by
    rw [mul_add,mul_one,←mul_div_assoc,div_eq_iff hN.ne' |>.mpr
      (by ring : N*(2*log P)*(reserve Z + 2*log P) =
       2*log P*(reserve Z + 2*log P)*N)]
    linarith only [s.lower,le_mul_of_one_le_left hd.le (by linarith only [s.large] : 1 ≤ 2*log P)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,sq_sqrt hn.le,sq_sqrt hw.le]
  exact ((div_le_iff₀' hw).mpr h₀).trans
    (le_self_pow₀ (le_add_of_nonneg_right (by positivity)) (by decide))

theorem amplification : (1+1/(N:ℝ))^5 ≤ 1+127/N := by
  have hN := s.posN
  have he := LogShell.ratio_seven (by linarith only [s.two] : (1:ℝ) ≤ N)
  rw [show 1/(LogShell.ratio (N:ℝ))^7 = (1+1/(N:ℝ))^7 by
    rw [show 1+1/(N:ℝ) = 1/LogShell.ratio N by unfold LogShell.ratio;field_simp,
      div_pow,one_pow]] at he
  exact le_trans (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity))
    (by decide : 5 ≤ (7:ℕ))) he

theorem compare :
    price (amp N n) (thickness P N n) ≤ E₀ n * (1 + rounding Z P/N) := by
  have hw := s.width_pos
  have hN := s.posN
  have hn := s.density
  have hd := s.budget_pos
  have hp := Dilute.twice_pos s.log_n
  have he : (√n)^5 = n^(5/2:ℝ) := by
    rw [sqrt_eq_rpow,←rpow_mul_natCast hn.le]
    norm_num
  have h₁ : price (amp N n) (thickness P N n) =
      E₀ n*((1+1/(N:ℝ))^5*(√(twiceLog n) / √(N*(2*log P)))) := by
    rw [price,thickness,←mul_div_assoc,←pow_succ,show (4:ℕ)+1=5 by rfl,amp,mul_pow,he,E₀]
    field_simp
  rw [h₁]
  refine mul_le_mul_of_nonneg_left ?_ s.base.le
  refine (mul_le_mul s.amplification s.relative_width (by positivity) (by positivity)).trans ?_
  rw [rounding]
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr (show 1 ≤ (N:ℝ) by linarith only [s.two])) hd.le]

end Steps

end LogTrial
end Moat
