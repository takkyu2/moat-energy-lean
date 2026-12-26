module

public import Moat.GraftState

/-! # Cancellation of the displaced two-annihilation term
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


theorem Cap.single (hu : Cap 4 u) (x : X) : Cap 4 (ann x u) :=
  (hu.lower x).mono (by decide)

theorem Cap.sub (h : Cap d u) (k : Cap d v) : Cap d (u-v) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (k.smul (-1))

theorem cap_omega : Cap d (omega X) := by
  have h : Fixed 0 (omega X) := by simpa only [omega,number_zero] using fixed_basis (0 : Occ X)
  exact (cap_fixed h).mono (Nat.zero_le _)

def coincide (z : ℂ) (x : X) : Module.End ℂ (Wave X) :=
  ann x * ann x + (2*z) • ann x + z^2 • (1 : Module.End ℂ (Wave X))

def source (u : Wave X) (z : ℂ) (x : X) :=
  ann x (ann x u) + (2*z) • ann x u + z^2 • omega X

omit [Fintype X] in
theorem coincide_apply (z : ℂ) (x : X) (u : Wave X) :
    coincide z x u = ann x (ann x u) + (2*z) • ann x u + z^2 • u := rfl

theorem cap_source (hu : Cap 4 u) (z : ℂ) (x : X) : Cap 4 (source u z x) :=
  (((hu.single x).single x).add ((hu.single x).smul _)).add (cap_omega.smul _)

theorem identity (hu : Cap 4 u) (z : ℂ) (x : X) :
    coincide z x (state u) =
      addProd u (source u z x) + prod (ann x u) (ann x u) +
        z^2 • (1/2:ℂ) • prod u u := by
  rw [coincide_apply,state_ann,ann_addProd,source,map_add,map_add,map_smul,map_smul,
    addProd_apply u (omega X),prod_comm u (omega X),omega_prod hu,state]
  simp only [smul_add]
  abel

def growth (u : Wave X) := 1 + 400000 * ‖u‖
def defect (u : Wave X) (z : ℂ) (x : X) :=
  growth u*‖source u z x‖ + 400000*‖ann x u‖^2 + 200000*‖z‖^2*‖u‖^2

theorem contact_le (hu : Cap 4 u) (z : ℂ) (x : X) :
    ‖coincide z x (state u)‖ ≤ defect u z x := by
  rw [identity hu,defect,growth]
  refine (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add
    (addProd_le hu (cap_source hu z x)) ?_)) ?_)
  · exact (small_prod (hu.single x) (hu.single x)).trans_eq (by ring)
  · rw [norm_smul,norm_smul,norm_pow]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (small_prod hu hu)
      (norm_nonneg _)) (sq_nonneg _)).trans_eq ?_
    norm_num
    ring

end Graft
end Moat
