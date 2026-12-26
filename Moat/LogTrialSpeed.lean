module

public import Moat.LogTrialBend

/-! # Preserving the first kinetic coefficient through all block costs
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

theorem drift :
    (𝒪*𝒢+gradient R (𝒪*𝒜))^2 ≤ 𝒢^2 + 21*((fee C)^2*ℰ^2/N) := by
  have hg := s.major_pos
  have ho := s.overhead_nonneg
  have h₀ := s.overlay
  have hn := s.npos
  have hf := s.fee_pos
  have he := s.unit_pos
  refine (pow_le_pow_left₀ (by positivity) s.inner 2).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right s.major_bound
    (by positivity : 0 ≤ 6*(fee C*(ℰ/N)))
  have h₂ := mul_le_mul_of_nonneg_left s.smaller (by positivity : 0 ≤ (fee C)^2)
  linear_combination h₁ + 9*h₂

theorem strip :
    fraction R B*(4*(𝒪*𝒢)+gradient R (𝒪*𝒜))^2 ≤ 289*((fee C)^2*ℰ^2/N) := by
  have hg := s.major_pos
  have ho := s.overhead_nonneg
  have h₀ := s.overlay
  have hn := s.npos
  have hk : 4*(𝒪*𝒢)+gradient R (𝒪*𝒜) ≤ 17*(fee C*ℰ) := by
    linarith only [mul_le_mul_of_nonneg_right s.twice hg,s.major_bound,
      s.edge_gradient,s.divided,le_mul_of_one_le_left s.unit_pos.le s.fee_one]
  have hh := s.fractional.trans (div_le_div_of_nonneg_left zero_le_one hn
    (le_self_pow₀ s.oneN (by decide)))
  exact (mul_le_mul hh (pow_le_pow_left₀ (by positivity) hk 2)
    (sq_nonneg _) (by positivity)).trans_eq (by ring)

theorem total :
    Duet.cost R B 𝒜 𝒢 + Mosaic.Ramp.bend R (𝒪*𝒜) (𝒪*𝒟) + 10*loss R B t 𝒜 𝒟 ≤
      price t w * allowance (10^14*(fee C)^2) N := by
  have hn := s.npos
  have hv : 0 ≤ (fee C)^2*ℰ^2/N := by positivity
  have he := s.major_eq
  rw [←s.price_eq,allowance] at he
  rw [Duet.cost,speed,allowance,←s.price_eq]
  linear_combination s.drift + s.strip + s.bend + 10*s.loss_le + he +
    (201+20*10^12)*s.margin + (10^14-511-20*10^12)*hv

end Box

end LogTrial
end Moat
