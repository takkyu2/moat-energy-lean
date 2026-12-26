module

public import Moat.DuetTrial

/-! # Four-particle amplitudes in a finite block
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


abbrev Four (X : Type) := X → Triple X
def symmetric (A : Four X) := (∀ i, Sym3 (A i)) ∧ ∀ i j, A i j = A j i
def vector : Four X →ₗ[ℂ] Wave X where
  toFun A := grade 3 fun i => triple (A i)
  map_add' f g := by simp only [grade,Pi.add_apply,map_add,sum_add_distrib,smul_add]
  map_smul' a f := by
    simp only [grade,Pi.smul_apply,map_smul,←smul_sum,RingHom.id_apply]
    module

theorem fixed (A : Four X) : Fixed 4 (vector A) :=
  grade_fixed fun _ => triple_fixed _

variable {A : Four X}

theorem drop (h : symmetric A) (i : X) :
    ann i (vector A) = triple (A i) := by
  refine grade_ann (f:=fun j => triple (A j)) (d:=3)
    (fun _ => triple_fixed _) (fun j k => ?_) i
  rw [triple_ann (h.1 k),triple_ann (h.1 j),h.2 j k]

theorem norm_sq (h : symmetric A) : ‖vector A‖^2 = (∑ i, cube (A i))/24 := by
  have he := (fixed A).mass
  simp only [drop h,fun i => triple_norm (h.1 i),←sum_div,Nat.cast_ofNat] at he
  linarith only [he]

def seed (V : Pair X) (T : Triple X) (A : Four X) := signal V T + vector A

theorem cap (V : Pair X) (T : Triple X) (A : Four X) : Cap 4 (seed V T A) :=
  (signal_cap V T).add (cap_fixed (fixed A))

theorem vac (V : Pair X) (T : Triple X) (A : Four X) : seed V T A 0 = 0 := by
  rw [seed,Finsupp.add_apply,signal_vac,fixed_novac (fixed A) (by decide),zero_add]

theorem leg (hv : Sym V) (ht : Sym3 T) (ha : symmetric A) (i : X) :
    ann i (seed V T A) = singleMap (V i) + pair (T i) + triple (A i) := by
  rw [seed,map_add,differ hv ht,drop ha]

end Quartet
end Moat
