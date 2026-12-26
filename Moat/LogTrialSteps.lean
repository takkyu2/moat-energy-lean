module

public import Moat.LogTrialDensity
public import Moat.Asymptotic

/-! # Rounding the logarithmic width loses a bounded additive amount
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

def reserve (Z : ℝ) := 2*log (4*Z^6)
def upperCost (C : ℝ) := 10^14*(fee C)^2

theorem Fixed.reserve_pos (c : Fixed b Z P C) : 0 < reserve Z := by
  have ht : 1 < 4*Z^6 := by linarith only [one_le_pow₀ c.one (n:=6)]
  exact mul_pos (by norm_num) (Real.log_pos ht)

theorem Fixed.large_fee (c : Fixed b Z P C) : C ≤ fee C := by
  unfold fee
  linarith only [le_self_pow₀ c.oneC (by decide : (2:ℕ) ≠ 0),c.posC]

structure Steps (b Z P C n : ℝ) (N : ℕ) : Prop extends Fixed b Z P C where
  density : 0 < n
  small_n : n < 1
  log_n : 1 < ell n
  upper : N*(2*log P) + reserve Z ≤ twiceLog n
  lower : twiceLog n ≤ N*(2*log P) + reserve Z + 2*log P
  half : twiceLog n ≤ 2*(N*(2*log P))
  many : 10^8*fee C ≤ N

theorem Fixed.round (c : Fixed b Z P C) :
    ∀ᶠ n in 𝓝[>] (0:ℝ), ∃ N : ℕ, Steps b Z P C n N := by
  let d := reserve Z
  let L := 2*log P
  have hd : 0 < d := c.reserve_pos
  have hl : 0 < L := c.log_pos
  filter_upwards [Dilute.small,Dilute.twice_top.eventually (eventually_ge_atTop (2*(d+L))),
    Dilute.twice_top.eventually (eventually_ge_atTop (10^8*fee C*L + d+L))] with n hn h₁ h₂
  let N := ⌊(twiceLog n-d)/L⌋₊
  have h₀ : 0 ≤ (twiceLog n-d)/L := div_nonneg (by linarith) hl.le
  have hu : (N:ℝ)*L ≤ twiceLog n-d := (le_div_iff₀ hl).mp (Nat.floor_le h₀)
  have hh : twiceLog n-d < ((N:ℝ)+1)*L := (div_lt_iff₀ hl).mp (Nat.lt_floor_add_one _)
  refine ⟨N,c,hn.1,hn.2.1,hn.2.2,?_,?_,?_,?_⟩
  · change N*L+d ≤ _
    linarith
  · change _ ≤ N*L+d+L
    linarith
  · change _ ≤ 2*(N*L)
    linarith
  apply le_of_mul_le_mul_right _ hl
  linarith only [h₂,hh]

namespace Steps
variable (s : Steps b Z P C n N)
include s

theorem two : (2:ℝ) ≤ N := by linarith only [s.many,s.large_fee,s.oneC]
theorem posN : 0 < (N:ℝ) := by linarith only [s.two]
theorem width_pos : 0 < N*(2*log P) := mul_pos s.posN s.log_pos

theorem scale : (4*Z^6)^2*(P^N)^2 ≤ 1/n * ell n := by
  have hz := s.pos
  have hp := s.ppos
  have hn := s.density
  have hl := zero_lt_one.trans s.log_n
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_mul (by positivity) hl.ne']
  have hh := s.upper
  rw [twiceLog,reserve] at hh
  change _ ≤ ell n + log (ell n)
  push_cast
  linarith only [hh]

end Steps

end LogTrial
end Moat
