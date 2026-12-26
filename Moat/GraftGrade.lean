module

public import Moat.GraftEstimate

/-! # Reconstruction of a homogeneous vector from its annihilation derivatives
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


theorem fixed_smul (h : Fixed d u) (z : ℂ) : Fixed d (z • u) :=
  fun m hm => h m (Finsupp.support_smul hm)

theorem fixed_add (h : Fixed d u) (k : Fixed d v) : Fixed d (u+v) := by
  intro m hm
  rcases mem_union.mp (Finsupp.support_add hm) with hl|hr
  · exact h m hl
  · exact k m hr

theorem fixed_omega : Fixed 0 (omega X) := by simpa only [omega,number_zero] using fixed_basis (0 : Occ X)

theorem fixed_norm (h : Fixed d u) (k : Fixed e v) (hne : d ≠ e) :
    ‖u+v‖^2 = ‖u‖^2+‖v‖^2 := by
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u v
    (Lift.disjoint h k hne)

theorem fixed_novac (h : Fixed d u) (hd : d ≠ 0) : u 0 = 0 := by
  by_contra he
  exact hd ((h 0 (Finsupp.mem_support_iff.mpr he)).symm.trans number_zero)

def grade (d : ℕ) (f : X → Wave X) : Wave X :=
  ((d:ℂ)+1)⁻¹ • ∑ i, cre i (f i)

theorem grade_fixed {f : X → Wave X} (h : ∀ i, Fixed d (f i)) :
    Fixed (d+1) (grade d f) := by
  refine fixed_smul ?_ _
  let S := Finsupp.supported ℂ ℂ {m : Occ X | number m = d+1}
  exact S.sum_mem (fun i _ => (h i).cre i)

theorem grade_ann {f : X → Wave X} (h : ∀ i, Fixed d (f i))
    (hs : ∀ i j, ann i (f j) = ann j (f i)) (x : X) :
    ann x (grade d f) = f x := by
  have hd : (d:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  rw [grade,map_smul,map_sum]
  simp only [ann_cre,hs x,sum_add_distrib,Lift.euler (h x),sum_ite_eq,mem_univ,
    ite_true,inv_smul_eq_iff₀ hd,add_smul,one_smul]

def single (f : X → ℂ) := grade 0 (fun x => f x • omega X)

theorem single_fixed (f : X → ℂ) : Fixed 1 (single f) :=
  grade_fixed fun _ => fixed_smul fixed_omega _

theorem single_ann (f : X → ℂ) (x : X) :
    ann x (single f) = f x • omega X :=
  grade_ann (fun i => fixed_smul fixed_omega (f i))
    (fun i j => by simp only [map_smul,ann_omega,smul_zero]) x

theorem single_norm (f : X → ℂ) : ‖single f‖^2 = weight f := by
  have h := (single_fixed f).mass
  simpa only [weight,single_ann,norm_smul,omega,basisKet_norm,mul_one,Nat.cast_one,one_mul]
    using h.symm

end Graft
end Moat
