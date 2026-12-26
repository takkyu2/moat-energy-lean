module

public import Moat.LogTrialRoom

/-! # The fourth tensor has negligible mass and contact leakage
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

theorem price_pos : 0 < price t w := by
  have := s.positive
  have := s.amp
  unfold price;positivity

theorem size_pos : 0 < size t w := by
  have := s.positive
  have := s.amp
  unfold size;positivity

theorem factor : Moss.cost N * w * N^5 ≤ 1 := by
  have := s.positive
  have h₀ : 0 ≤ Moss.cost N := by unfold Moss.cost;positivity
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s.oneN (by decide : 5 ≤ (8:ℕ)))
    (by positivity)) s.moss

theorem extra : t^2*Moss.cost N ≤ 1/N^2 := by
  have hw := s.positive
  have ht := s.amp
  have hn := s.npos
  have h₀ : 0 ≤ Moss.cost N := by unfold Moss.cost;positivity
  rw [le_div_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le s.amplitude 2)
    (by positivity : 0 ≤ Moss.cost N * N^2)
  have hx : w ≤ (N:ℝ) := s.tiny.trans s.oneN
  linarith only [he,mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ Moss.cost N*w*N^4),s.factor]

theorem four_mass (hu : second T ≤ C*size t w/N) :
    Moss.mass4 T t N ≤ 312*C*size t w/N^3 := by
  have hn := s.npos
  have hs := s.size_pos
  have hc := s.posC
  have h₀ : 0 ≤ Moss.cost N := by unfold Moss.cost;positivity
  rw [Moss.mass4, mul_assoc 312]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left s.extra (by norm_num : (0:ℝ) ≤ 312))
    hu (LogShell.second_pos _) (by positivity)).trans_eq (by ring)

theorem four_trace :
    t^2*Moss.cost N*(t^6/w^2) ≤ price t w/N := by
  have hw := s.positive
  have ht := s.amp
  have hn := s.npos
  have h₀ : 0 ≤ Moss.cost N := by unfold Moss.cost;positivity
  unfold price
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hn]
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le s.amplitude 4)
    (by positivity : 0 ≤ t^4*Moss.cost N*N)
  linarith only [he,mul_le_mul_of_nonneg_right s.factor (by positivity : 0 ≤ t^4*w^3)]

theorem four_loss (hu : second T ≤ C*size t w/N)
    (ha : first (Moss.absolute T) ≤ C*(t^6/w^2)) :
    Moss.loss4 T t N ≤ 496*C*price t w/N := by
  have hn := s.npos
  have hc := s.posC
  have hp := s.price_pos
  have h₀ : 0 ≤ Moss.cost N := by unfold Moss.cost;positivity
  have h₁ : t^2*Moss.cost N*first (Moss.absolute T) ≤ C*price t w/N := by
    refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ t^2*Moss.cost N)).trans ?_
    rw [mul_left_comm,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left s.four_trace hc.le
  have h₂ : t^2*Moss.mass4 T t N ≤ 312*C*price t w/N := by
    refine (mul_le_mul_of_nonneg_left (s.four_mass hu) (sq_nonneg _)).trans ?_
    rw [←mul_div_assoc,show t^2*(312*C*size t w) = 312*C*(t^2*size t w) by ring,
      s.pivot]
    field_simp
    exact s.small_log
  rw [Moss.loss4]
  linear_combination 288*h₁ + 2/3*h₂

end Room

end LogTrial
end Moat
