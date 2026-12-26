module

public import Moat.GraftNorm
public import Moat.Dimer

/-! # Truncation at the second power of a cluster vector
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


def omega (X : Type) : Wave X := basisKet 0

omit [Fintype X] in
theorem omega_vac : omega X 0 = 1 := by simp [omega,basisKet]

omit [Fintype X] in
theorem ann_omega (x : X) : ann x (omega X) = 0 := ann_zero _ _ rfl

theorem zero_of_ann {u : Wave X} (hv : u 0 = 0) (h : ∀ x, ann x u = 0) : u = 0 := by
  have ha := norm_mass u
  simp [mass,h,hv] at ha
  exact norm_eq_zero.mp (le_antisymm
    (le_of_sq_le_sq (by simpa using ha) (le_refl 0)) (norm_nonneg _))

theorem omega_prod (hu : Cap d u) : prod (omega X) u = u := by
  induction d generalizing u with
  | zero =>
    apply sub_eq_zero.mp
    apply zero_of_ann
    · rw [Finsupp.sub_apply,vac,omega_vac,one_mul,sub_self]
    · intro x
      rw [map_sub,deriv,ann_omega,hu.empty]
      simp
  | succ d ih =>
    apply sub_eq_zero.mp
    apply zero_of_ann
    · rw [Finsupp.sub_apply,vac,omega_vac,one_mul,sub_self]
    · intro x
      rw [map_sub,deriv,ann_omega,ih (hu.lower x)]
      simp

/-- The linearized multiplication by 1 + u. -/
def addProd (u : Wave X) : Module.End ℂ (Wave X) := 1 + prod u

def state (u : Wave X) := omega X + u + (1/2:ℂ) • prod u u

theorem addProd_apply (u v : Wave X) : addProd u v = v + prod u v := rfl

theorem state_vac (hv : u 0 = 0) : state u 0 = 1 := by
  simp only [state,Finsupp.add_apply,omega_vac,hv,Finsupp.smul_apply,vac]
  simp

theorem state_lower (hv : u 0 = 0) : 1 ≤ ‖state u‖ := by
  simpa only [state_vac hv,norm_one] using component_le (state u) 0

theorem state_ann (u : Wave X) (x : X) :
    ann x (state u) = addProd u (ann x u) := by
  rw [state,map_add,map_add,ann_omega,zero_add,map_smul,deriv,
    prod_comm (ann x u),addProd_apply]
  module

theorem ann_addProd (u v : Wave X) (x : X) :
    ann x (addProd u v) = addProd u (ann x v) + prod (ann x u) v := by
  rw [addProd_apply,map_add,deriv,addProd_apply]
  abel

theorem addProd_le (hu : Cap 4 u) (hv : Cap 4 v) :
    ‖addProd u v‖ ≤ (1 + 400000*‖u‖)*‖v‖ := by
  rw [addProd_apply,add_mul,one_mul]
  exact (norm_add_le ..).trans (add_le_add le_rfl (small_prod hu hv))

theorem state_ga (u : Wave (Site L)) (x : Site L) :
    ga x (state u) = addProd u (ga x u) := by
  simp only [ga_apply,state_ann,HC.stencil_map]

end Graft
end Moat
