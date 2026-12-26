module

public import Moat.QuartetContact

/-! # Orthogonal kinetic expenses of the three sectors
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

variable {V : Pair (Site B)} {T : Triple (Site B)} {A : Four (Site B)}
    {m : Site B → ℂ}

omit [NeZero B] in
theorem symmetric_move (hs : ∀ i, Sym3 (A i)) (x : Site B) : Sym3 (stencil A x) := by
  constructor
  · intro j k l
    simp only [stencil,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,show ∀ y, A y j k l = A y j l k
      from fun y => (hs y).1 j k l]
  intro j k
  simp only [stencil,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,show ∀ y, A y j k = A y k j
    from fun y => (hs y).2 j k]

theorem motion (hv : Sym V) (ht : Sym3 T) (ha : symmetric A) (x : Site B) :
    ‖ga x (seed V T A)‖^2 = rate (stencil V x) (stencil T x) + cube (stencil A x)/6 := by
  simp only [ga_apply,leg hv ht ha,HC.stencil_add,HC.stencil_map]
  exact split_three _ (sym_stencil ht.1 x) (symmetric_move ha.1 x)

theorem second (hv : Sym V) (ht : Sym3 T) (ha : symmetric A) (x : Site B) :
    ‖ga2 x (seed V T A)‖^2 = rate (stencil (stencil V) x) (stencil (stencil T) x) +
      cube (stencil (stencil A) x)/6 := by
  rw [ga2_apply,show (fun i => ga i (seed V T A)) =
      fun i => singleMap (stencil V i) + pair (stencil T i) + triple (stencil A i) by
    funext i
    simp only [ga_apply,leg hv ht ha,HC.stencil_add,HC.stencil_map]]
  simp only [HC.stencil_add,HC.stencil_map]
  exact split_three _ (sym_stencil (sym_stencil ht.1) x)
    (symmetric_move (symmetric_move ha.1) x)

end Quartet
end Moat
