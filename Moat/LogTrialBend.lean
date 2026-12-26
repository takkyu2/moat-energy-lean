module

public import Moat.LogTrialLeak

/-! # Kinetic error from the interpolating strip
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

theorem edge_gradient : gradient R (𝒪*𝒜) ≤ ℰ/N := by
  have hn := s.npos
  have hw := s.positive
  have hr := s.rpos
  have hu := s.unit_pos
  have ha := s.amount_pos
  have h₁ : 8*Mosaic.Ramp.rate R ≤ 16/R := by
    rw [Mosaic.Ramp.rate]
    field_simp
    linarith only [pi_le_four]
  rw [gradient]
  refine (mul_le_mul h₁ (mul_le_mul_of_nonneg_right s.twice ha.le)
    (mul_nonneg s.overhead_nonneg ha.le) (by positivity)).trans ?_
  rw [amount]
  field_simp
  have he : (32:ℝ) ≤ N^5 := (by linarith only [s.largeN] : (32:ℝ) ≤ N).trans
    (le_self_pow₀ s.oneN (by decide))
  linarith only [mul_le_mul_of_nonneg_right he (show (0:ℝ) ≤ N^5 by positivity),s.low]

theorem rate_pos : 0 < Mosaic.Ramp.rate R := by
  have := s.rpos
  rw [Mosaic.Ramp.rate];positivity

theorem overlay : 0 ≤ gradient R (𝒪*𝒜) := by
  have := s.overhead_nonneg
  have := s.amount_pos
  have := s.rate_pos
  rw [gradient];positivity

theorem bend : Mosaic.Ramp.bend R (𝒪*𝒜) (𝒪*𝒟) ≤ 200*(fee C*ℰ^2/N) := by
  have hd := s.minor_pos
  have ha := s.amount_pos
  have ho := s.overhead_nonneg
  have hr := s.rate_pos
  have he := s.edge_gradient
  rw [gradient] at he
  have hh : 4*(𝒪*𝒟)+48*Mosaic.Ramp.rate R*(𝒪*𝒜) ≤ 8*𝒟+6*(ℰ/N) := by
    linarith only [he,mul_le_mul_of_nonneg_right s.twice hd]
  rw [Mosaic.Ramp.bend]
  refine (pow_le_pow_left₀ (by positivity) hh 2).trans ?_
  linarith only [sq_nonneg (8*𝒟-6*(ℰ/N)),s.norm_minor,s.smaller,s.normal]

theorem margin : fee C*ℰ^2/N ≤ (fee C)^2*ℰ^2/N :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_self_pow₀ s.fee_one (by decide)) (sq_nonneg _)) (by positivity)

theorem major_bound : 𝒢 ≤ 2*fee C*ℰ := by
  have he := s.unit_pos
  have hc := s.fee_pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [s.major_eq,←s.price_eq,mul_pow,mul_comm (ℰ^2)]
  exact mul_le_mul_of_nonneg_right (s.errors.trans (le_self_pow₀
    (by linarith only [s.fee_one]) (by decide))) (sq_nonneg _)

theorem inner : 𝒪*𝒢+gradient R (𝒪*𝒜) ≤ 𝒢+3*(fee C*(ℰ/N)) := by
  have hn := s.npos
  have h₁ := mul_le_mul_of_nonneg_right s.growth s.major_pos
  have h₂ := div_le_div_of_nonneg_right s.major_bound hn.le
  have h₃ := le_mul_of_one_le_left (div_nonneg s.unit_pos.le hn.le) s.fee_one
  linear_combination h₁ + h₂ + h₃ + s.edge_gradient

end Box

end LogTrial
end Moat
