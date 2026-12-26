module

public import Moat.GraftContact

/-! # Norm, kinetic and pair bounds for the normalized block vector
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


omit [NeZero L] in
theorem cap_stencil {v : Site L → Wave X} (h : ∀ i, Cap d (v i)) (i : Site L) :
    Cap d (stencil v i) :=
  (((((h _).add (h _)).add (h _)).add (h _)).smul _).sub (h i)

def block (u : Wave X) := unitVec (state u)

theorem block_unit (hv : u 0 = 0) : ‖block u‖ = 1 :=
  unitVec_norm (lt_of_lt_of_le zero_lt_one (state_lower hv))

omit [Fintype Y] in
theorem block_bound (hv : u 0 = 0) (A : Wave X →ₗ[ℂ] Wave Y) :
    ‖A (block u)‖ ≤ ‖A (state u)‖ := by
  rw [block,unitVec,map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (state_lower hv))

theorem block_ann (hu : Cap 4 u) (hv : u 0 = 0) (x : X) :
    ‖ann x (block u)‖ ≤ growth u*‖ann x u‖ := by
  refine (block_bound hv (ann x)).trans ?_
  rw [state_ann]
  exact addProd_le hu (hu.single x)

theorem block_contact (hu : Cap 4 u) (hv : u 0 = 0) (z : ℂ) (x : X) :
    ‖coincide z x (block u)‖ ≤ defect u z x :=
  (block_bound hv _).trans (contact_le hu z x)

theorem cap_ga {u : Wave (Site L)} (hu : Cap 4 u) (x : Site L) :
    Cap 4 (ga x u) :=
  cap_stencil hu.single x

theorem block_ga {u : Wave (Site L)} (hu : Cap 4 u) (hv : u 0 = 0) (x : Site L) :
    ‖ga x (block u)‖ ≤ growth u*‖ga x u‖ := by
  refine (block_bound hv _).trans ?_
  rw [state_ga]
  exact addProd_le hu (cap_ga hu x)

def ga2 (x : Site L) := stencil ga x

omit [NeZero L] in
theorem ga2_apply (x : Site L) (u : Wave (Site L)) :
    ga2 x u = stencil (fun i => ga i u) x := rfl

theorem block_ga2 {u : Wave (Site L)} (hu : Cap 4 u) (hv : u 0 = 0) (x : Site L) :
    ‖ga2 x (block u)‖ ≤ growth u*‖ga2 x u‖ := by
  refine (block_bound hv _).trans ?_
  simp only [ga2_apply,state_ga,HC.stencil_map]
  exact addProd_le hu (cap_stencil (cap_ga hu) x)

end Graft
end Moat
