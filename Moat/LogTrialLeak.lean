module

public import Moat.LogTrialSmall

/-! # Pair loss after displacement and interpolation to the hard sector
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

theorem norm_minor : 𝒟^2 = fee C*ℰ^2/N := by rw [s.price_eq,s.small_eq]

theorem normal : ℰ^2/N ≤ fee C*ℰ^2/N :=
  div_le_div_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _) s.fee_one) (by positivity)

theorem minor_le : 𝒟 ≤ ℰ := by
  apply le_of_sq_le_sq _ s.unit_pos.le
  rw [s.norm_minor,div_le_iff₀ s.npos]
  exact (mul_le_mul_of_nonneg_right s.fee_le (sq_nonneg _)).trans_eq (mul_comm ..)

theorem divided : ℰ/N ≤ ℰ := div_le_self s.unit_pos.le s.oneN

theorem smaller : (ℰ/N)^2 ≤ ℰ^2/N := by
  have hn := s.npos
  rw [div_pow]
  exact div_le_div_of_nonneg_left (sq_nonneg _) hn (le_self_pow₀ s.oneN (by decide))

theorem leak : leakage B t 𝒜 𝒟 ≤ 2*𝒟 + 600000*(ℰ/N) := by
  rw [leakage]
  linarith only [mul_le_mul_of_nonneg_right s.twice s.minor_pos,s.amp_square,s.block_square]

theorem square_leak : leakage B t 𝒜 𝒟 ^ 2 ≤ 10^12*(fee C*ℰ^2/N) := by
  have hd := s.minor_pos
  have he := s.unit_pos
  have ho := s.overhead_nonneg
  have hp : 0 ≤ leakage B t 𝒜 𝒟 := by rw [leakage];positivity
  have hx := pow_le_pow_left₀ hp s.leak 2
  linarith only [hx,s.norm_minor,s.smaller,s.normal,sq_nonneg 𝒟,
    sq_nonneg (2*𝒟-600000*(ℰ/N))]

theorem wall : leakage B t 𝒜 𝒟 + 16*(𝒪*𝒜)^2 + 10*t*(𝒪*𝒜) ≤ 10^6*(N^5*ℰ) := by
  have ht := s.amp
  have ha := s.amount_pos
  have he := s.unit_pos
  have hm := mul_le_mul_of_nonneg_right s.twice ha.le
  have h₁ := pow_le_pow_left₀ (mul_nonneg s.overhead_nonneg ha.le) hm 2
  have h₂ := mul_le_mul_of_nonneg_left hm ht.le
  have h₃ := le_mul_of_one_le_left he.le (one_le_pow₀ s.oneN (n:=5))
  linarith only [s.leak,s.minor_le,s.divided,s.amp_square,s.amp_cross,h₁,h₂,h₃,he]

theorem wall_loss :
    fraction R B * (leakage B t 𝒜 𝒟 + 16*(𝒪*𝒜)^2 + 10*t*(𝒪*𝒜))^2 ≤
      10^12*(fee C*ℰ^2/N) := by
  have ht := s.amp
  have ha := s.amount_pos
  have hd := s.minor_pos
  have ho := s.overhead_nonneg
  have hn := s.npos
  have hp : 0 ≤ leakage B t 𝒜 𝒟 := by rw [leakage];positivity
  refine (mul_le_mul s.fractional (pow_le_pow_left₀ (by positivity) s.wall 2)
    (sq_nonneg _) (by positivity)).trans ?_
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left (s.smaller.trans s.normal)
    (by norm_num : (0:ℝ) ≤ 10^12))
  field_simp

theorem loss_le : loss R B t 𝒜 𝒟 ≤ 2*10^12*(fee C*ℰ^2/N) := by
  rw [loss,pairError]
  linarith only [s.square_leak,s.wall_loss]

end Box

end LogTrial
end Moat
