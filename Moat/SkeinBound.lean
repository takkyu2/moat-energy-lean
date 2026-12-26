module

public import Moat.SkeinNormal

/-! # Combined multiplier estimate with sharp unweighted leading terms
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Skein

open Moat.Twill
variable {L : ℕ} [NeZero L] {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y z k p q : Site L} {a b d t B : ℝ} {n : ℕ}

open Moat.LocalTest Moat.Aegis
variable {X : Type} [Fintype X] {A : Symbol L I}
    {U : Input L I (Wave X)} {H : Site L → X → ℂ}

variable {V W : Index L → Wave X} {r e : ℝ}

variable {J : Type} [Fintype J] {C : Symbol L J} {D : ℝ}

def raw (U : Input L I (Wave X)) := ∑ y, ∑ i, ‖U y i‖^2

def single (d : ℝ) (H : Site L → X → ℂ) (U : Input L I (Wave X)) :=
  ∑ y, ∑ i, localMass (crop d y H) (U y i)

def pair (d : ℝ) (H : Site L → X → ℂ) (U : Input L I (Wave X)) :=
  ∑ y, ∑ i, Guard.twice (crop d y H) (U y i)

def outputCost (A : Symbol L I) (U : Input L I (Wave X)) :=
  total (build A U)

theorem apply_bound (hH : Cradle.Canon H r) (hr : 1 ≤ r)
    (hd : 0 < d) (he : 0 < e) (he' : e ≤ 1)
    (hA : Regular d B 6 A) (hC : Regular d D 8 C)
    (U : Input L I (Wave X)) (T : Input L J (Wave X)) :
    (∑ x, ‖physical H (field A U) (field C T) x‖^2) ≤
      r*outputCost A U + 2*r^2*outputCost C T + 2*r*e*(4^4*D*raw T) +
      (6*r^2/e)*(4^6*B*single d H U + 4^6*D*single d H T + 4^8*D*pair d H T) := by
  have hp := zero_lt_one.trans_le hr
  have h₆ := hC.down.down
  have h₄ := h₆.down.down
  have ht : total (field A U) = outputCost A U := isometry _
  have hw : total (field C T) = outputCost C T := isometry _
  refine (normal hH hr hd he he' (field A U) (field C T)).trans ?_
  rw [ht,hw]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (charge_zero hd h₄ T) (by positivity))) (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (weighted_mass hd hA U H) (weighted_mass hd h₆ T H))
        (weighted_twice hd hC T H)) (by positivity))

end Skein
end Moat
