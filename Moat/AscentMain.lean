module

public import Moat.AscentSize

/-! # The leading cost of the normalized trial
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace Ascent
open Contour
variable {R B : ℕ} {x z r K β τ δ M C I κ c χ d : ℝ}

open Scatter Tube

def root (κ : ℝ) := √(κ^15/phaseI)
def remainder (κ C c : ℝ) := (1+1/(κ-1))*(6*(c*(κ^6*(4*(6+(2+C)^2)))))

theorem root_pos (hk : 0 < κ) : 0 < root κ := by
  have := phaseI_pos
  unfold root
  positivity

theorem root_sq (hk : 0 < κ) : root κ ^ 2 = κ^15/phaseI := by
  have := phaseI_pos
  exact sq_sqrt (by positivity)

theorem thickness (s : Zone x z) (hk : 0 < κ) :
    (1+(κ-1))*tone κ x^2 / ((1/κ)^4*z^4) ≤ κ^7*width x z^2 := by
  have hx := s.pos
  have hz := s.zpos
  unfold tone width
  rw [add_sub_cancel]
  apply le_of_eq
  field_simp

theorem motion_calc (s : Zone x z) (hk : 0 < κ) (C c : ℝ) :
    energyBound C (κ-1) (κ^7) (width x z) (retainI (1/κ))
      (c/broad x z) (tone κ x) =
      (κ^14/phaseI+remainder κ C c/z^8)*(x^10/z^2) := by
  have hx := s.pos
  have hz := s.zpos
  have hi := phaseI_pos
  unfold energyBound tone width broad retainI remainder
  field_simp

theorem motion_le (hk : 1 < κ) (C : ℝ) (hc : 0 < c) :
    ∀ᶠ z : ℝ in atTop, ∀ {x}, Zone x z →
    energyBound C (κ-1) (κ^7) (width x z) (retainI (1/κ))
      (c/broad x z) (tone κ x) ≤ motion (root κ) x z ^2 := by
  have h := zero_lt_one.trans hk
  have hd : 0 < κ^15/phaseI-κ^14/phaseI :=
    sub_pos.mpr (div_lt_div_of_pos_right (pow_lt_pow_right₀ hk (by decide)) phaseI_pos)
  filter_upwards [eventually_price (a:=remainder κ C c) hd] with z ha
  intro x s
  have hz := s.zpos
  have hx := s.pos
  have hr : 0 ≤ remainder κ C c := by
    have := sub_pos.mpr hk
    unfold remainder
    positivity
  rw [motion_calc s h,motion,div_pow,mul_pow,root_sq h]
  have hb := s.decay hr ha (by decide : 1 ≤ 8)
  rw [show (x^5)^2=x^10 by ring, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [hb]) (by positivity)

end Ascent
end Moat
