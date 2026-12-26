module

public import Moat.PatchCut

/-! # Substitution of the number and kinetic bounds at the dilute scale
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Patchwork
open Moat.Chords Moat.Shear Moat.Fringe
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
open Moat.Ascent
variable {x z a b ε β δ : ℝ} {m n j : ℕ}
variable {N : ℕ} {ψ : Wave (Site L)} {h D U V H c : ℝ}

theorem resources (s : Zone x z) (hC : 0 < C) (hh : x^3/z ≤ h)
    (hn : (N:ℝ) ≤ C*x^4*volume L) (hk : kinetic ψ ≤ C*x^10/z^2*volume L) :
    bound N ψ h ((1+C)*x^2) ∧
    √N ≤ (1+C)*x^2*√(volume L) ∧ √(kinetic ψ) ≤ (1+C)*x^5/z*√(volume L) := by
  have hx := s.pos
  have hz := s.zpos
  have hv := volume_pos L
  have ht : 2*C ≤ (1+C)^2 := by nlinarith only [sq_nonneg C]
  have ht' : C ≤ (1+C)^2 := by linarith only [ht,hC]
  refine ⟨?_,sqrt_le_iff.mpr ⟨by positivity,hn.trans ?_⟩,
    sqrt_le_iff.mpr ⟨by positivity,hk.trans ?_⟩⟩
  · have hq : kinetic ψ/h^2 ≤ C*x^4*volume L := by
      refine (div_le_div_of_nonneg_left (kinetic_nonneg _) (by positivity)
        (pow_le_pow_left₀ (by positivity) hh 2)).trans ?_
      exact (div_le_div_of_nonneg_right hk (sq_nonneg _)).trans_eq (by field_simp)
    refine (add_le_add hn hq).trans ?_
    convert mul_le_mul_of_nonneg_right ht (show 0 ≤ x^4*volume L by positivity) using 1 <;> ring
  · rw [mul_pow,sq_sqrt hv.le]
    convert mul_le_mul_of_nonneg_right ht' (show 0 ≤ x^4*volume L by positivity) using 1 <;> ring
  rw [mul_pow,sq_sqrt hv.le]
  convert mul_le_mul_of_nonneg_right ht' (show 0 ≤ x^10/z^2*volume L by positivity) using 1 <;> ring

theorem ratios (s : Zone x z) (hb : 0 < b) (hc : 0 ≤ c) (hj : √(j:ℝ) ≤ 2*z^2) :
    c*x^2/(b*x^2*z^2) ≤ c/b ∧ c*x^2/(b*x^2*z^2)*√(j:ℝ) ≤ 2*(c/b) := by
  have hx := s.pos
  have hz := s.zpos
  constructor
  · field_simp
    exact le_mul_of_one_le_right hc (one_le_pow₀ s.one)
  · refine (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ c*x^2/(b*x^2*z^2))).trans_eq ?_
    field_simp

end Patchwork
end Moat
