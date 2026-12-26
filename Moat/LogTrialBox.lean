module

public import Moat.LogTrialFit

/-! # Choice of integral box and transition widths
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

structure Box (b Z P C : ℝ) (N : ℕ) (w t : ℝ) (R B : ℕ) : Prop extends Room b Z P C N w t where
  block : 4 ∣ B
  ramp : 0 < R
  low : (N:ℝ)^10 ≤ R*w
  rampUpper : R*w ≤ 2*N^10
  wide : (N:ℝ)^24 ≤ B*w
  thin : B*w ≤ 8*N^24
  many : 10^8*fee C ≤ N

theorem Room.round (s : Room b Z P C N w t) (i : ℕ) :
    ∃ m : ℕ, 0 < m ∧ (N:ℝ)^i ≤ m*w ∧ m*w ≤ 2*N^i := by
  have hw := s.positive
  have hn := s.npos
  have h : 1 ≤ (N:ℝ)^i/w := by
    rw [le_div_iff₀ hw,one_mul]
    exact s.tiny.trans (one_le_pow₀ s.oneN)
  refine ⟨⌈(N:ℝ)^i/w⌉₊,Nat.ceil_pos.mpr (by positivity),
    (div_le_iff₀ hw).mp (Nat.le_ceil _),?_⟩
  rw [←le_div_iff₀ hw,mul_div_assoc]
  linarith only [Nat.ceil_lt_add_one (show 0 ≤ (N:ℝ)^i/w by positivity),h]

theorem Room.box (s : Room b Z P C N w t) (hh : 10^8*fee C ≤ N) :
    ∃ R B, Box b Z P C N w t R B := by
  obtain ⟨R,hr,hl,hu⟩ := s.round 10
  obtain ⟨D,_,hd,hd'⟩ := s.round 24
  exact ⟨R,4*D,s,dvd_mul_right _ _,hr,hl,hu,
    by push_cast;linarith only [hd,show 0 ≤ (N:ℝ)^24 by positivity],by push_cast;linarith,hh⟩

namespace Box
variable (s : Box b Z P C N w t R B)
include s

theorem bpos : 0 < (B:ℝ) := by
  have hh := lt_of_lt_of_le (pow_pos s.npos 24) s.wide
  exact pos_of_mul_pos_left hh s.positive.le

theorem rpos : 0 < (R:ℝ) := by exact_mod_cast s.ramp

theorem right : 2*R ≤ B := by
  have hw := s.positive
  have h₀ : (4:ℝ) ≤ N^14 :=
    (by linarith only [s.largeN] : (4:ℝ) ≤ N).trans (le_self_pow₀ s.oneN (by decide))
  have he : 2*(R:ℝ) ≤ B := by
    apply le_of_mul_le_mul_right _ hw
    linarith only [s.rampUpper,s.wide,mul_le_mul_of_nonneg_left h₀ (show 0 ≤ (N:ℝ)^10 by positivity)]
  exact_mod_cast he

theorem fractional : fraction R B ≤ 1/(N:ℝ)^12 := by
  have hn := s.npos
  have hw := s.positive
  have h₀ : 8 ≤ (N:ℝ)^2 :=
    (by linarith only [s.largeN] : (8:ℝ) ≤ N).trans (le_self_pow₀ s.oneN (by decide))
  rw [fraction,div_le_div_iff₀ s.bpos (by positivity)]
  apply le_of_mul_le_mul_right _ hw
  linarith only [s.wide,mul_le_mul_of_nonneg_right s.rampUpper (by positivity : 0 ≤ (N:ℝ)^12),
    mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ (N:ℝ)^22)]

theorem mesh : 2*Atlas.step B*(Z*N^5) ≤ w := by
  have hn := s.npos
  have hb := s.bpos
  have hz := s.pos
  have hz' := s.huge.trans s.coeff
  have he : 4*π ≤ (N:ℝ)^18 :=
    (by linarith only [s.largeN,pi_le_four] : 4*π ≤ (N:ℝ)).trans (le_self_pow₀ s.oneN (by decide))
  rw [Atlas.step,←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hb]
  have hh := mul_le_mul he hz' hz.le (by positivity)
  linarith only [s.wide,mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (N:ℝ)^5)]

end Box

end LogTrial
end Moat
