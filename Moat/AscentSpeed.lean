module

public import Moat.AscentMass

/-! # Kinetic cost of the overlapping windows
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace Ascent
open Contour
variable {R B : ℕ} {x z r K β τ δ M C I κ c χ d : ℝ}

open Mosaic.Ramp Duet

def multiplier (χ y : ℝ) := ((1+y)*χ+32*y)^2+8*y^10*(8*χ+32)^2

namespace Layout
variable (s : Layout x z R B)
include s

theorem drift (h : 3200000 ≤ z) :
    gradient R (overhead B (size x z)*size x z) ≤ 32*z⁻¹*(x^5/z) := by
  have hx := s.pos
  have hz := s.zpos
  have ha := size_pos s.toZone
  have ho := overhead_nonneg B ha.le
  have hr : 0 ≤ Mosaic.Ramp.rate R := by unfold Mosaic.Ramp.rate; positivity
  rw [gradient]
  calc
    _ ≤ 8*(2*x^2/z^10)*(2*size x z) := by
      have := s.rate
      have := s.twice h
      gcongr
    _ = 32/z^6/z*(x^5/z) := by unfold size; field_simp; norm_num
    _ ≤ _ := by
      rw [← div_eq_mul_inv]
      gcongr
      exact div_le_self (by norm_num) (one_le_pow₀ s.one)

theorem window (hχ : 0 < χ) (h : 3200000 ≤ z) :
    Duet.cost R B (size x z) (motion χ x z) ≤ multiplier χ z⁻¹ * (x^10/z^2) := by
  have hx := s.pos
  have hz := s.zpos
  have ha := size_pos s.toZone
  have ho := overhead_nonneg B ha.le
  have hu : 0 < motion χ x z := by unfold motion; positivity
  have hr : 0 ≤ gradient R (overhead B (size x z)*size x z) := by
    unfold gradient Mosaic.Ramp.rate
    positivity
  have hf : 0 ≤ Mosaic.Ramp.fraction R B := by unfold Mosaic.Ramp.fraction; positivity
  have hw : overhead B (size x z) * motion χ x z ≤ (1+z⁻¹)*χ*(x^5/z) := by
    refine (mul_le_mul_of_nonneg_right (s.weight h) hu.le).trans_eq ?_
    unfold motion
    field_simp
  have ht : 4*(overhead B (size x z)*motion χ x z) ≤ 8*χ*(x^5/z) := by
    have he := mul_le_mul_of_nonneg_right (s.twice h) hu.le
    rw [show 8*χ*(x^5/z) = 8*motion χ x z by unfold motion;ring]
    linarith only [he]
  have hd := s.drift h
  have hj : gradient R (overhead B (size x z)*size x z) ≤ 32*(x^5/z) := by
    refine hd.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact mul_le_of_le_one_right (by norm_num) (inv_le_one_of_one_le₀ s.one)
  rw [Duet.cost,speed]
  calc
    _ ≤ ((1+z⁻¹)*χ*(x^5/z)+32*z⁻¹*(x^5/z))^2 +
        8/z^10*(8*χ*(x^5/z)+32*(x^5/z))^2 := by
      have := s.fraction
      gcongr
    _ = _ := by unfold multiplier; ring

end Layout
end Ascent
end Moat
