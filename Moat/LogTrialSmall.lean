module

public import Moat.LogTrialUnits

/-! # Small block amplitudes and displacement errors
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

theorem root {j : ℕ} (hj : j ≤ 140) : √w*(N:ℝ)^j ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow,sq_sqrt s.positive.le,←pow_mul,one_pow]
  exact s.spare (by omega)

theorem amp_le : 𝒜 ≤ N^6*w*√w := by
  have hw := s.positive
  rw [amount]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left s.unit_small
    (by positivity : 0 ≤ (N:ℝ)^4)) hw.le).trans_eq ?_
  field_simp

theorem block_amp : B*𝒜 ≤ 8*N^30*√w := by
  have hw := s.positive
  refine (mul_le_mul_of_nonneg_left s.amp_le (Nat.cast_nonneg B)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right s.thin (by positivity : 0 ≤ N^6*√w)]

theorem growth : 𝒪 ≤ 1 + 1/N := by
  have hn := s.npos
  rw [overhead,add_le_add_iff_left,le_div_iff₀ hn]
  have hx : 400000*8 ≤ (N:ℝ)^2 := by nlinarith only [s.largeN]
  linarith only [mul_le_mul_of_nonneg_right s.block_amp hn.le,
    mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ N^31*√w),s.root (j:=33) (by decide)]

theorem overhead_nonneg : 0 ≤ 𝒪 := Duet.overhead_nonneg _ s.amount_pos.le
theorem twice : 𝒪 ≤ 2 := s.growth.trans (by linarith only [div_le_self zero_le_one s.oneN])

theorem ratio : 𝒜 ≤ t/N^2 := by
  have hw := s.positive
  have hn := s.npos
  have ht := s.amp
  rw [amount,unit,div_le_div_iff₀ hw (by positivity)]
  have he := mul_le_mul_of_nonneg_right s.amplitude (by positivity : 0 ≤ N^6*t*√w)
  linarith only [he,mul_le_mul_of_nonneg_right (s.root (j:=7) (by decide)) (mul_pos ht hw).le]

theorem amp_square : 𝒜^2 ≤ ℰ/N := by
  have hw := s.positive
  have hn := s.npos
  have hu := s.unit_pos
  rw [amount,div_pow,mul_pow,div_le_div_iff₀ (by positivity) hn]
  linarith only [mul_le_mul_of_nonneg_right s.unit_small
    (by positivity : 0 ≤ N^9*ℰ),mul_le_mul_of_nonneg_right (s.root (j:=11) (by decide))
      (by positivity : 0 ≤ ℰ*w^2)]

theorem block_square : t^2*(B*𝒜)^2 ≤ ℰ/N := by
  have hw := s.positive
  have ht := s.amp
  have hn := s.npos
  have ha := s.amount_pos
  have he := pow_le_pow_left₀ (by positivity) s.block_amp 2
  have hc : (64:ℝ) ≤ N := by linarith only [s.largeN]
  have hv := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ N^61*√w)
  have hf : 64*N^61*√w ≤ 1 := by linarith only [hv,s.root (j:=62) (by decide)]
  rw [unit,le_div_iff₀ hn]
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ t^2*N),
    mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ t^2*√w)]

theorem amp_cross : t*𝒜 ≤ N^5*ℰ := by
  have hw := s.positive
  have hu := s.unit_pos
  rw [amount,←mul_div_assoc,div_le_iff₀ hw]
  linarith only [mul_le_mul_of_nonneg_right s.amplitude (by positivity : 0 ≤ N^4*ℰ)]

end Box

end LogTrial
end Moat
