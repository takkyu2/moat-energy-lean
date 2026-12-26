module

public import Moat.AscentMain

/-! # Loss of normalization in one block
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace Ascent
open Contour
variable {R B : ℕ} {x z r K β τ δ M C I κ c χ d : ℝ}

open Duet
namespace Layout
variable (s : Layout x z R B)
include s

theorem factor : B*size x z ≤ 8*(x*z^22) := by
  have hx := s.pos
  have hz := s.zpos
  unfold size
  linarith only [mul_le_mul_of_nonneg_right s.thin (by positivity : 0 ≤ x*z^2)]

theorem weight (h : 3200000 ≤ z) : overhead B (size x z) ≤ 1+1/z := by
  have hz := s.zpos
  rw [overhead]
  gcongr
  rw [le_div_iff₀ hz]
  linarith only [mul_le_mul_of_nonneg_right s.factor hz.le,
    s.toZone.gain (by norm_num : (0:ℝ) ≤ 3200000) (show 3200000 ≤ 1*z by linarith)
      (by decide : 23 < 100)]

theorem twice (h : 3200000 ≤ z) : overhead B (size x z) ≤ 2 := by
  linarith only [s.weight h,div_le_self (show (0:ℝ) ≤ 1 by norm_num) s.one]

theorem leak (hk : 0 < κ) (h : 3200000 ≤ z) (hh : 25600000*κ^2 ≤ z) :
    leakage B (tone κ x) (size x z) (residue x z) ≤ 3*residue x z := by
  have hx := s.pos
  have hz := s.zpos
  have hp : 0 ≤ residue x z := by unfold residue; positivity
  have he : 400000*size x z^2 ≤ residue x z/2 := by
    unfold size residue
    field_simp
    linarith only [s.toZone.gain (by norm_num : (0:ℝ) ≤ 800000)
      (show 800000 ≤ 1*z by linarith) (by decide : 6 < 100)]
  have hf : 200000*tone κ x^2*(B*size x z)^2 ≤ residue x z/2 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by unfold size; positivity) s.factor 2) (by positivity)).trans ?_
    unfold tone residue
    field_simp
    linarith only [s.toZone.gain (by positivity : 0 ≤ 25600000*κ^2)
      (show 25600000*κ^2 ≤ 1*z by linarith) (by decide : 46 < 100)]
  unfold leakage
  linarith only [mul_le_mul_of_nonneg_right (s.twice h) hp,he,hf]

end Layout
def contactCost (κ : ℝ) := 9 + 8*(3+64+20*κ)^2

theorem contact_pos (κ : ℝ) : 0 < contactCost κ := by unfold contactCost; positivity

theorem size_pos (s : Zone x z) : 0 < size x z := by
  have := s.pos
  have := s.zpos
  unfold size
  positivity

theorem residue_pos (s : Zone x z) : 0 < residue x z := by
  have := s.pos
  have := s.zpos
  unfold residue
  positivity

end Ascent
end Moat
