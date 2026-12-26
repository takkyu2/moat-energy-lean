module

public import Moat.MeltDecay

/-! # Linear convergence rate of the massive area remainder
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Melt

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ

variable {a s : ℝ} {q : Momentum}

def remainder (q : Momentum) (a : ℝ) :=
  ∫ s in Set.Ioc (0:ℝ) 8, distortion q s * damp a s

theorem remainder_bound (hs : SharpArea q) (hw : WideArea q) (hj : 0 < J q)
    (ha : 0 < a) :
    |remainder q a - tail q| ≤ (8*areaC^2*π/(J q)^3) * a := by
  have hi := distortion_integrable hs hw hj
  have hh := damp_integrable hi ha
  let B := 4*areaC^2/(J q)^3
  have hB : 0 ≤ B := by unfold B; positivity
  have hi' := (resolvent_integrable (sq_pos_of_pos ha)).const_mul (B * (2*a^2))
  rw [remainder,tail,←integral_sub hh hi,←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi'.integrableOn ?_).trans ?_
  rotate_left
  · refine (setIntegral_le_integral hi' (Eventually.of_forall ?_)).trans ?_
    · intro s
      dsimp
      positivity
    rw [integral_const_mul,resolvent_integral (sq_pos_of_pos ha),sqrt_sq ha.le]
    unfold B
    exact le_of_eq (by field_simp; ring)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hx
  rw [←mul_sub_one,norm_mul,Real.norm_eq_abs (damp a s - 1),mul_assoc]
  exact mul_le_mul (distortion_cap hs hw hj hx.1) (damp_bound ha s) (abs_nonneg _) hB

end Melt
end Moat
