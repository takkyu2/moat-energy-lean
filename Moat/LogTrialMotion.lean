module

public import Moat.LogTrialWeight

/-! # Cost of both kinetic moments after inserting the quartic correction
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

namespace Room
variable (s : Room b Z P C N w t)
include s

theorem allowance_le : allowance C N ≤ 2*C := by
  rw [allowance]
  linarith only [s.main,div_le_self s.posC.le s.oneN]

theorem second_energy (he : expense Q f T ≤ price t w * allowance C N) :
    second (lift Q T) ≤ 4*C*price t w := by
  have hv := he.trans (mul_le_mul_of_nonneg_left s.allowance_le s.price_pos.le)
  rw [expense,level] at hv
  linarith only [hv,LogShell.first_pos (push f)]

theorem four_motion (hu : second T ≤ C*size t w/N)
    (he : expense Q f T ≤ price t w * allowance C N) :
    Moss.motion4 Q T t N ≤ 10^9*C^2*price t w/N := by
  have hn := s.npos
  have hc := s.posC
  have hp := s.price_pos
  have h₀ : 0 ≤ Moss.cost N := by unfold Moss.cost;positivity
  have h₁ : t^2*second T ≤ C^2*price t w := by
    refine (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans ?_
    rw [←mul_div_assoc,mul_left_comm,s.pivot]
    have hl := s.room.trans s.huge
    field_simp
    exact hl
  have h₂ : t^2*Moss.cost N*second (lift Q T) ≤ 4*C^2*price t w/N := by
    refine (mul_le_mul s.extra (s.second_energy he) (LogShell.second_pos _) (by positivity)).trans ?_
    field_simp
    exact one_le_mul_of_one_le_of_one_le s.oneN s.oneC
  rw [Moss.motion4,Sprig.toll,Moss.priceStep]
  have h₃ : t^2*second T/N ≤ C^2*price t w/N := div_le_div_of_nonneg_right h₁ hn.le
  have h₄ : 0 ≤ C^2*price t w/N := by positivity
  linear_combination (2304*400000)*h₃ + 576*h₂ + 78397696*h₄

theorem level_bound (hf : first f ≤ C*N^4*size t w) (hu : second T ≤ C*size t w/N) :
    level f T + Moss.mass4 T t N / 6 ≤ N^8*size t w := by
  have hn := s.npos
  have hc := s.posC
  have hs := s.size_pos
  have he : second T ≤ C*N^4*size t w := by
    refine (hu.trans (div_le_self (by positivity) s.oneN)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le (one_le_pow₀ s.oneN)) hs.le
  have hv := (s.four_mass hu).trans (div_le_self (by positivity) (one_le_pow₀ s.oneN))
  have hx := mul_le_mul_of_nonneg_right
    ((by linarith only [s.stages,s.posC] : 54*C ≤ (N:ℝ)).trans
      (le_self_pow₀ s.oneN (by decide : (4:ℕ) ≠ 0))) (by positivity : 0 ≤ N^4*size t w)
  rw [level]
  linarith only [hf,he,hv,hx,le_mul_of_one_le_left (mul_pos hc hs).le
    (one_le_pow₀ s.oneN (n:=4)),mul_pos hc hs]

end Room

end LogTrial
end Moat
