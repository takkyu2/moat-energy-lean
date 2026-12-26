module

public import Moat.Quartet

/-! # Exact two-annihilation identities through grade four
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Quartet
open Moat.Graft Moat.Bath
variable {X : Type} [Fintype X] {V : Pair X} {T : Triple X}
    {B R : ℕ} [NeZero B] {x y : Site B} {t n a b d g h v : ℝ}


variable {A : Four X}

theorem split_three (f : X → ℂ) (hv : Sym V) (ht : Sym3 T) :
    ‖singleMap f + pair V + triple T‖^2 = rate f V + cube T/6 := by
  have he : ⟪singleMap f + pair V, triple T⟫_ℂ = 0 := by
    have hf : Fixed 1 (singleMap f) := single_fixed _
    rw [inner_add_left,Lift.disjoint hf (triple_fixed T) (by decide),
      Lift.disjoint (pair_fixed V) (triple_fixed T) (by decide),add_zero]
  simpa only [←sq,split f hv,triple_norm ht] using
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ he

theorem leg_sq (hv : Sym V) (ht : Sym3 T) (ha : symmetric A) (i : X) :
    ‖ann i (seed V T A)‖^2 = rate (V i) (T i) + cube (A i)/6 := by
  rw [leg hv ht ha,split_three _ (ht.1 i) (ha.1 i)]

theorem contact (hv : Sym V) (ht : Sym3 T) (ha : symmetric A) (i : X)
    (z : ℂ) (hz : V i i = -z^2) :
    source (seed V T A) z i = singleMap (T i i + (2*z) • V i)
      + pair (A i i + (2*z) • T i) + (2*z) • triple (A i) := by
  rw [source,leg hv ht ha,map_add,map_add,singleMap_ann,pair_ann (ht.1 i),
    triple_ann (ha.1 i),hz,map_add,map_add,map_smul,map_smul]
  simp only [smul_add,neg_smul]
  abel

theorem contact_sq (hv : Sym V) (ht : Sym3 T) (ha : symmetric A) (i : X)
    (z : ℂ) (hz : V i i = -z^2) :
    ‖source (seed V T A) z i‖^2 = weight (T i i + (2*z) • V i) +
      square (A i i + (2*z) • T i)/2 + 2*‖z‖^2*cube (A i)/3 := by
  have hp : Sym (A i i + (2*z) • T i) := by
    intro j k
    simp only [Pi.add_apply,Pi.smul_apply,(ha.1 i).1 i j k,ht.1 i j k]
  have hg : Sym3 ((2*z) • A i) := by
    constructor
    · intro j k l
      simp only [Pi.smul_apply,(ha.1 i).1 j k l]
    intro j k
    simp only [Pi.smul_apply,(ha.1 i).2 j k]
  rw [contact hv ht ha i z hz,←map_smul,split_three _ hp hg,←triple_norm hg,
    map_smul,norm_smul,norm_mul,mul_pow,mul_pow,triple_norm (ha.1 i),rate]
  norm_num
  ring

end Quartet
end Moat
