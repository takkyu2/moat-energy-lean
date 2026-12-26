module

public import Moat.LogTrialSpeed

/-! # Slack for restoring the canonical density
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace LogTrial

open Moat.Duet Moat.Contour
variable {B R N : ℕ}
    {Z C P L t w n a b d g y x v : ℝ}

open Mosaic.Ramp

local notation "𝒜" => amount N t w
local notation "𝒟" => minor C N t w
local notation "𝒢" => major C N t w
local notation "ℰ" => unit t w
local notation "𝒪" => overhead B (amount N t w)

namespace Box
variable (s : Box b Z P C N w t R B)
include s

theorem loss_small : loss R B t 𝒜 𝒟 ≤ t^2/(2*N) := by
  have hw := s.positive
  have hn := s.npos
  have ht := s.amp
  have hf := s.fee_pos
  refine s.loss_le.trans ?_
  rw [s.price_eq,price]
  field_simp
  have h₁ : 4*10^12 ≤ (N:ℝ)^3 := by
    have hx := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^6) s.largeN 3
    linarith only [hx]
  have h₂ := pow_le_pow_left₀ ht.le s.amplitude 2
  have h₃ := mul_le_mul (mul_le_mul h₁ s.fee_le hf.le (by positivity)) h₂
    (sq_nonneg _) (by positivity)
  have h₄ := pow_le_of_le_one hw.le s.tiny (by decide : (3:ℕ) ≠ 0)
  linarith only [mul_le_mul_of_nonneg_right h₃ hw.le,
    mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ (N:ℝ)^6),s.spare (i:=6) (by decide)]

theorem lower_tone : 4*(𝒪*𝒜) ≤ t/(4*N) := by
  have hn := s.npos
  have ht := s.amp
  have h₀ := (mul_le_mul_of_nonneg_right s.twice s.amount_pos.le).trans
    (mul_le_mul_of_nonneg_left s.ratio (by norm_num : (0:ℝ) ≤ 2))
  refine (mul_le_mul_of_nonneg_left h₀ (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  field_simp
  linarith only [s.largeN]

theorem feasible (h : n ≤ t^2*(1-1/N)) :
    4*(𝒪*𝒜) ≤ t ∧ n+loss R B t 𝒜 𝒟 ≤ (t-4*(𝒪*𝒜))^2 := by
  have ht := s.amp
  have hn := s.npos
  refine ⟨s.lower_tone.trans (div_le_self ht.le (by linarith only [s.oneN])),?_⟩
  have hv := mul_le_mul_of_nonneg_left s.lower_tone ht.le
  linear_combination h + s.loss_small + 2*hv + sq_nonneg (4*(𝒪*𝒜))

theorem hard (hn : 0 < n) (hn' : n < 1) (h : n ≤ t^2*(1-1/N)) :
    reduced .hard n ≤ price t w * allowance (10^14*(fee C)^2) N := by
  have : NeZero B := ⟨(by exact_mod_cast s.bpos : 0 < B).ne'⟩
  exact (s.trial s.block s.ramp s.right s.mesh s.size_eq.ge s.amount_pos.le s.small_eq.ge
    s.minor_pos s.major_eq.ge s.major_pos hn hn' (s.feasible h).1 (s.feasible h).2).trans s.total

end Box

theorem Room.bound (s : Room b Z P C N w t) (hh : 10^8*fee C ≤ N)
    (hn : 0 < n) (hn' : n < 1) (h : n ≤ t^2*(1-1/N)) (u : Repulsion) :
    reduced u n ≤ price t w * allowance (10^14*(fee C)^2) N := by
  obtain ⟨R,B,hb⟩ := s.box hh
  exact (reduced_le_hard u hn hn').trans (hb.hard hn hn' h)

end LogTrial
end Moat
