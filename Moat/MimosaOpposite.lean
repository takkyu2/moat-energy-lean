module

public import Moat.MimosaCross
public import Moat.MimosaFocus

/-! # A normalized low-leg measurement on the opposite axis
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

variable {P Q : Bool × J → X → ℂ} {o : Bool}

theorem branch_sum (P : Bool × J → X → ℂ) (ha : 0 < a) (o : Bool) (v : Wave X) :
    (∑ j, ‖arm P ha (o,j) v‖^2) = 4*a*localMass (branch P o) (resolve P ha v) := by
  simp only [arm,LinearMap.smul_apply,LinearMap.comp_apply,norm_smul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,sq_sqrt ha.le,localMass,mul_sum,branch]
  norm_num

theorem branch_le (P : Bool × J → X → ℂ) (ha : 0 < a) (o : Bool) (v : Wave X) :
    ∑ j, ‖arm P ha (o,j) v‖^2 ≤ ‖v‖^2 := by
  refine le_trans ?_ (bounded P ha v)
  rw [branch_sum,bill]
  exact mul_le_mul_of_nonneg_left (component ..) (by positivity)

theorem branch_active (hp : Parallel P) (ha : 0 < a) (o : Bool) (v : Wave X) :
    a*(∑ j, ‖arm P ha (o,j) v‖^2) ≤ 4*localMass (branch P o) v := by
  rw [branch_sum]
  linarith only [partial_le (hp o) (layers P o) ha v]

theorem opposite (hp : Parallel P) (hq : Parallel Q) (hs : Apart P Q)
    (hm : Match P Q v) (he : 0 < e) (ha : 0 < a)
    (ht : Guard.trace P + Guard.trace Q ≤ e^2*a) (o : Bool) :
    a*(∑ j, ‖arm Q ha (o,j) (focus P ha (!o) v)‖^2) ≤
      4*(4*a*mixCost (branch P o) (branch P (!o)) (resolve P ha v) +
        Olive.slack P ha v + e*Valve.charge P a v) := by
  refine (branch_active hq ha o _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact equivalent (hp o) (layers P o)
      (fun i j => hs.flip (o,i) j) (fun i j => hs.flip (o,i) (!o,j))
      (fun i j => hs (o,i) (o,j)) (fun i => hm (o,i)) he ha
      ((add_le_add (part_trace P o) (part_trace Q o)).trans ht)

end Mimosa
end Moat
