module

public import Moat.LogTrialSteps

/-! # Restoring the target density and fixing the scale of the tube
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

def amp (N : ℕ) (n : ℝ) := (1+1/N)*√n
def thickness (P : ℝ) (N : ℕ) (n : ℝ) := amp N n/√(N*(2*log P))

namespace Steps
variable (s : Steps b Z P C n N)
include s

theorem amplitude_pos : 0 < amp N n := by
  have := s.density
  unfold amp;positivity

theorem thickness_pos : 0 < thickness P N n :=
  div_pos s.amplitude_pos (sqrt_pos.mpr s.width_pos)

theorem amp_sq : amp N n ^ 2 = (1+1/N)^2*n := by
  rw [amp,mul_pow,sq_sqrt s.density.le]

theorem lower_mass : n ≤ amp N n ^ 2 * (1-1/N) := by
  have hn := s.density
  have hp := s.posN
  rw [s.amp_sq]
  field_simp
  nlinarith only [s.two]

theorem upper_mass : amp N n ^ 2 ≤ 4*n := by
  have hn := s.density
  have hp := s.posN
  rw [s.amp_sq]
  have ht : 1+1/(N:ℝ) ≤ 2 := by rw [←le_sub_iff_add_le',div_le_iff₀ hp];linarith only [s.two]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) ht 2).trans
    (by norm_num)) hn.le

theorem tune :
    amp N n^2 = N*(2*log P)*(thickness P N n)^2 := by
  have hp := s.width_pos
  rw [thickness,div_pow,sq_sqrt hp.le,mul_div_cancel₀ _ hp.ne']

theorem top : Z^2*thickness P N n*P^N ≤ 1/Z^4 := by
  have hz := s.pos
  have hn := s.density
  have he : ell n ≤ 2*(N*(2*log P)) := by
    have hh := s.half
    rw [twiceLog] at hh
    linarith only [hh,Real.log_pos s.log_n]
  have hx := mul_le_mul s.scale s.upper_mass (sq_nonneg _)
    (by have := zero_lt_one.trans s.log_n;positivity)
  have hu : (4*Z^6)^2*(P^N)^2*amp N n^2 ≤ 4*ell n := by
    refine hx.trans_eq ?_
    field_simp
  have hh := s.width_pos
  rw [s.tune] at hu
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ zero_le_one
  apply le_of_mul_le_mul_right _ hh
  linarith only [hu,he,hh]

theorem fit : Room b Z P C N (thickness P N n) (amp N n) := by
  have hf := s.large_fee
  exact ⟨s.toFixed,by linarith only [s.many,hf,s.posC],
    s.thickness_pos,s.amplitude_pos,s.tune,s.top⟩

theorem energy (u : Repulsion) :
    reduced u n ≤ price (amp N n) (thickness P N n)*allowance (upperCost C) N :=
  s.fit.bound s.many s.density s.small_n s.lower_mass u

end Steps

end LogTrial
end Moat
