module

public import Moat.AscentContact

/-! # A density buffer uniform in the repulsion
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

theorem density_room (hk : 1 < κ) :
    ∀ᶠ z : ℝ in atTop, ∀ {x R B}, Layout x z R B →
      4*(overhead B (size x z)*size x z) ≤ tone κ x ∧
      x^4+loss R B (tone κ x) (size x z) (residue x z) ≤
        (tone κ x-4*(overhead B (size x z)*size x z))^2 := by
  have hk' := zero_lt_one.trans hk
  have hκ := sub_pos.mpr hk
  filter_upwards [eventually_ge_atTop (3200000:ℝ),eventually_ge_atTop (25600000*κ^2),
    eventually_price (a:=16) hκ,eventually_price (a:=contactCost κ) hκ] with z h hh hf hg
  intro x R B s
  have hx := s.pos
  have hz := s.zpos
  have hu : (κ+1)/2*x^2 ≤ tone κ x-4*(overhead B (size x z)*size x z) := by
    have hj := mul_le_mul_of_nonneg_right (s.twice h) (size_pos s.toZone).le
    have hi := mul_le_mul_of_nonneg_right (s.toZone.gain (by norm_num) hf
      (by decide : 2 < 100)) (sq_nonneg x)
    unfold size tone at *
    linarith only [hj,hi]
  refine ⟨sub_nonneg.mp ((by positivity : 0 ≤ (κ+1)/2*x^2).trans hu),?_⟩
  have hl : contactCost κ * residue x z^2 ≤ (κ-1)*x^4 := by
    calc
      _ = contactCost κ/z^4*x^6*x^4 := by unfold residue; field_simp
      _ ≤ (κ-1)*1*x^4 := by
        have hd := s.toZone.decay (contact_pos κ).le hg (by decide : 1 ≤ 4)
        have hm : x^6 ≤ 1 := pow_le_one₀ hx.le s.tiny
        gcongr
      _ = _ := by ring
  have hv := (s.loss_bound hk' h hh).trans hl
  exact (show _ ≤ ((κ+1)/2*x^2)^2 by
    linarith only [hv,mul_nonneg (sq_nonneg (κ-1)) (by positivity : 0 ≤ x^4)]).trans
    (pow_le_pow_left₀ (by positivity) hu 2)

end Ascent
end Moat
