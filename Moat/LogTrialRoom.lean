module

public import Moat.LogTrial

/-! # The exponential room left by the top window absorbs all block cutoffs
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

structure Room (b Z P C : ℝ) (N : ℕ) (w t : ℝ) : Prop extends Fixed b Z P C where
  stages : 10^6*C ≤ N
  positive : 0 < w
  amp : 0 < t
  tune : t^2 = N*(2*log P)*w^2
  edge : Z^2*w*P^N ≤ 1/Z^4

theorem power (N : ℕ) : (N:ℝ) ≤ 2^N := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith only [ih,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=n)]

namespace Room
variable (s : Room b Z P C N w t)
include s

theorem largeN : (10:ℝ)^6 ≤ N := by linarith only [s.oneC,s.stages]
theorem oneN : (1:ℝ) ≤ N := by linarith only [s.largeN]
theorem npos : 0 < (N:ℝ) := zero_lt_one.trans_le s.oneN
theorem nat : 0 < N := by exact_mod_cast s.npos
theorem coeff : C ≤ N := by linarith only [s.stages,s.posC]
theorem small_log : 2*log P ≤ N := (s.room.trans s.huge).trans s.coeff

theorem slim : w*P^N ≤ 1 := by
  have hz := s.pos
  have hp := s.ppos
  have hw := s.positive
  calc
    _ ≤ Z^2*(w*P^N) := le_mul_of_one_le_left (by positivity) (one_le_pow₀ s.one)
    _ ≤ 1/Z^4 := by rw [←mul_assoc];exact s.edge
    _ ≤ 1 := div_le_self zero_le_one (one_le_pow₀ s.one)

theorem spare {i : ℕ} (hi : i ≤ 300) : w*N^i ≤ 1 := by
  have hw := s.positive
  have he : (N:ℝ)^i ≤ (2^300 : ℝ)^N := by
    rw [←pow_mul,mul_comm,pow_mul]
    exact (pow_le_pow_right₀ s.oneN hi).trans
      (pow_le_pow_left₀ (by positivity) (power N) _)
  exact (mul_le_mul_of_nonneg_left
    (he.trans (pow_le_pow_left₀ (by positivity) s.aspect N)) hw.le).trans s.slim

theorem tiny : w ≤ 1 := by simpa using s.spare (i:=0) (by decide)

theorem moss : Moss.cost N * w * N^8 ≤ 1 := by
  have hn : 1 ≤ N := s.nat
  have hw := s.positive
  have hc : Moss.cost N ≤ (2^24:ℝ)^N := by
    have ht : (144:ℝ)*32^2 ≤ (2^18:ℝ)^N := by
      refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2^18) hn)
      norm_num
    rw [Moss.cost,Moss.scale,mul_pow,←mul_assoc]
    refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ ((8:ℝ)^N)^2)).trans_eq ?_
    rw [←pow_mul _ N 2,mul_comm N,pow_mul _ 2 N,←mul_pow];norm_num
  have he := mul_le_mul hc (pow_le_pow_left₀ (by positivity) (power N) 8)
    (by positivity) (by positivity)
  rw [←pow_mul _ N 8,mul_comm N,pow_mul _ 8 N,←mul_pow] at he
  have hs := he.trans (pow_le_pow_left₀ (by positivity)
    ((by rw [←pow_add];exact pow_le_pow_right₀ (by norm_num) (by decide) : (2:ℝ)^24 * 2^8 ≤ 2^300).trans s.aspect) N)
  linarith only [s.slim,mul_le_mul_of_nonneg_left hs hw.le]

theorem amplitude : t ≤ N*w := by
  have hw := s.positive
  apply le_of_sq_le_sq _ (by positivity)
  rw [s.tune,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (by rw [sq];exact mul_le_mul_of_nonneg_left s.small_log (by positivity)) (sq_nonneg _)

theorem pivot : t^2 * size t w = N*(2*log P)*price t w := by
  have hw := s.positive
  unfold size price
  rw [s.tune]
  field_simp

end Room

end LogTrial
end Moat
