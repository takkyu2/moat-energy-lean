module

public import Moat.BathTensor

/-! # Symmetric multiplication of finite Fock vectors via the lift of addition
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Graft
open Moat.Bath
variable {X Y : Type} [Fintype X] [Fintype Y] {d e j L : ℕ} [NeZero L]
    {u v w : Wave X} {x y : X} {a b c t : ℝ}


def fold (X : Type) : X ⊕ X → X → ℂ := Sum.elim row row

def merge (u v : Wave X) := Lift.lift (fold X) (tensor u v)

theorem lift_vac (f : X → Y → ℂ) (φ : Wave X) : Lift.lift f φ 0 = φ 0 := by
  rw [ket_expansion φ,map_sum]
  simp only [Finsupp.finsetSum_apply,map_smul,Finsupp.smul_apply]
  refine sum_congr rfl fun m _ => ?_
  rw [Lift.lift_basis]
  by_cases h : number m = 0
  · rw [h,Lift.zero]
    simp [basisKet]
  have hv : Lift.sectorMap f (number m) (basisKet m) 0 = 0 := by
    by_contra he
    exact h ((Lift.fixed _ _ _ _ (Finsupp.mem_support_iff.mpr he)).symm.trans number_zero)
  have hm : basisKet m 0 = 0 := by
    by_contra he
    exact h ((fixed_basis m _ (Finsupp.mem_support_iff.mpr he)).symm.trans number_zero)
  rw [hv,hm]

theorem merge_vac (u v : Wave X) : merge u v 0 = u 0 * v 0 := by
  rw [merge,lift_vac]
  rfl

theorem merge_ann (x : X) (u v : Wave X) :
    ann x (merge u v) = merge (ann x u) v + merge u (ann x v) := by
  unfold merge
  rw [←row_lower x (Lift.lift (fold X) (tensor u v)),Lift.lift_lower,←map_add]
  apply congrArg
  rw [lower_apply,Fintype.sum_sum_type]
  simp [Lift.pull,fold,row_left,row,ann_left,ann_right,ite_smul]

def prod : Wave X →ₗ[ℂ] Wave X →ₗ[ℂ] Wave X where
  toFun u := {
    toFun v := (1/2 : ℂ) • (merge u v + merge v u)
    map_add' v w := by simp only [merge,map_add,LinearMap.add_apply,smul_add];abel
    map_smul' a v := by
      simp only [merge,map_smul,LinearMap.smul_apply,smul_add,RingHom.id_apply]
      module }
  map_add' a b := by
    apply LinearMap.ext
    intro u
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,merge,map_add,smul_add]
    abel
  map_smul' a u := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.coe_mk,AddHom.coe_mk,merge,map_smul,LinearMap.smul_apply,smul_add,RingHom.id_apply]
    module

theorem prod_apply (u v : Wave X) : prod u v = (1/2 : ℂ) • (merge u v + merge v u) := rfl

theorem prod_comm (u v : Wave X) : prod u v = prod v u := by
  rw [prod_apply,prod_apply,add_comm]

theorem vac (u v : Wave X) : prod u v 0 = u 0 * v 0 := by
  rw [prod_apply,Finsupp.smul_apply,Finsupp.add_apply,merge_vac,merge_vac,smul_eq_mul]
  ring

theorem deriv (x : X) (u v : Wave X) :
    ann x (prod u v) = prod (ann x u) v + prod u (ann x v) := by
  simp only [prod_apply,map_smul,map_add,merge_ann,smul_add]
  abel

end Graft
end Moat
