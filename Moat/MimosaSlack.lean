module

public import Moat.MimosaEnergy

/-! # Saturation passes to an orthogonal copy of the same list
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Mimosa
open Moat.LocalTest Moat.Guard Moat.Dual Moat.Valve Moat.Sorrel
variable {X I J K : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K]
    {F G : I → X → ℂ} {B : J → X → ℂ} {C : K → X → ℂ} {a b e : ℝ}
    {v w : Wave X}
set_option maxHeartbeats 800000


theorem perturbation (hs : Apart F G) (hm : Match F G v)
    (he : 0 < e) (ha : 0 < a) (ht : Guard.trace F + Guard.trace G ≤ e^2*a) (w : Wave X) :
    2*e*(⟪w,occ G v-occ F v⟫_ℂ).re ≤ e^2*(a*‖w‖^2+localMass F v) := by
  refine perturb ha he ?_ w
  rw [norm_sub_rev]
  exact (hm.distance hs).trans (mul_le_mul_of_nonneg_right ht (mass_nonneg ..))

theorem slack (hs : Apart F G) (hm : Match F G v) (he : 0 < e)
    (ha : 0 < a) (ht : Guard.trace F + Guard.trace G ≤ e^2*a) :
    2*e*Olive.slack G ha v ≤ 2*e^2*Valve.charge F a v + Olive.slack F ha v := by
  let w := offset G ha v
  have h₀ : denominator G a w = denominator F a (offset F ha v) + (occ G v-occ F v) := by
    rw [residual,residual]
    module
  have h₁ : Olive.slack G ha v =
      (⟪w,denominator F a (offset F ha v)⟫_ℂ).re + (⟪w,occ G v-occ F v⟫_ℂ).re := by
    rw [←Complex.add_re,←inner_add_right,←h₀,denom_re]
    rfl
  have h₂ : a*‖w‖^2+localMass F v ≤ Valve.charge F a v :=
    add_le_add (mul_le_mul_of_nonneg_left (small G ha v) ha.le) le_rfl
  have h₃ := energy F ha w (offset F ha v) e
  rw [h₁]
  unfold Olive.slack
  linarith only [h₃,perturbation hs hm he ha ht w,
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg e),
    mul_le_mul_of_nonneg_left (exterior hs ha v) (sq_nonneg e)]

end Mimosa
end Moat
