module

public import Moat.AscentLeak

/-! # Total contact loss and the canonical density constraint
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace Ascent
open Contour
variable {R B : ℕ} {x z r K β τ δ M C I κ c χ d : ℝ}

open Duet Mosaic.Ramp
namespace Layout
variable (s : Layout x z R B)
include s

theorem edge (hk : 0 < κ) (h : 3200000 ≤ z) (hh : 25600000*κ^2 ≤ z) :
    leakage B (tone κ x) (size x z) (residue x z) +
      16*(overhead B (size x z)*size x z)^2 +
      10*tone κ x*(overhead B (size x z)*size x z) ≤ (3+64+20*κ)*x^5*z^2 := by
  have hx := s.pos
  have hz := s.zpos
  have ha := size_pos s.toZone
  have ho := overhead_nonneg B ha.le
  have ht : 0 < tone κ x := by unfold tone; positivity
  have hd : residue x z ≤ x^5*z^2 := by
    apply (div_le_self (by positivity : 0 ≤ x^5) (one_le_pow₀ s.one)).trans
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ s.one)
  have he : size x z^2 ≤ x^5*z^2 := by
    unfold size
    field_simp
    exact s.toZone.use (by decide)
  calc
    _ ≤ 3*(x^5*z^2)+16*(2*size x z)^2+10*tone κ x*(2*size x z) := by
      have hj := (s.leak hk h hh).trans (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 3))
      have hb := s.twice h
      gcongr
    _ ≤ _ := by unfold size tone at *; linarith only [he]

theorem loss_bound (hk : 0 < κ) (h : 3200000 ≤ z) (hh : 25600000*κ^2 ≤ z) :
    loss R B (tone κ x) (size x z) (residue x z) ≤ contactCost κ * residue x z^2 := by
  have hx := s.pos
  have hz := s.zpos
  have ha := size_pos s.toZone
  have ho := overhead_nonneg B ha.le
  have ht : 0 < tone κ x := by unfold tone; positivity
  have hl : 0 ≤ leakage B (tone κ x) (size x z) (residue x z) := by
    have := residue_pos s.toZone
    unfold leakage
    positivity
  have hf : 0 ≤ Mosaic.Ramp.fraction R B := by unfold Mosaic.Ramp.fraction; positivity
  rw [loss,pairError]
  calc
    _ ≤ (3*residue x z)^2 + 8/z^10*((3+64+20*κ)*x^5*z^2)^2 := by
      have he := s.edge hk h hh
      have hj := s.leak hk h hh
      have hb := s.fraction
      gcongr
    _ = (9 + 8*(3+64+20*κ)^2/z^2)*residue x z^2 := by
      unfold residue
      field_simp
      ring
    _ ≤ _ := by
      unfold contactCost
      gcongr
      exact div_le_self (by positivity) (one_le_pow₀ s.one)

end Layout
end Ascent
end Moat
