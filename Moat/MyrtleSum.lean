module

public import Moat.MyrtleInput

/-! # Moment estimates for either of two mode windows
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Myrtle
open Moat.LocalTest Moat.Guard Moat.Dual Moat.Aegis Moat.Skein
variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
    {L : ℕ} [NeZero L] {a b d : ℝ}


theorem combined {V c : ℝ} {F : Site L → X → ℂ} {T : Input L I (Wave X)}
    (hc : 0 < c) (ha : 1 ≤ c*a^2) (hb : 1 ≤ c*a^4)
    (h : a^2*single d F T + a^4*pair d F T ≤ V) :
    single d F T + pair d F T ≤ c*V := by
  have hs : 0 ≤ single d F T := sum_nonneg fun _ _ => sum_nonneg fun _ _ => mass_nonneg ..
  have ht : 0 ≤ pair d F T := sum_nonneg fun _ _ => sum_nonneg fun _ _ => twice_nonneg ..
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hc.le)
  rw [mul_add,← mul_assoc,← mul_assoc]
  exact add_le_add (le_mul_of_one_le_left hs ha) (le_mul_of_one_le_left ht hb)

end Myrtle
end Moat
