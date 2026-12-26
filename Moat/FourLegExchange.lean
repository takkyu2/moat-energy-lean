module

public import Moat.FourLegWave

/-! # Exchanging position variables of a fixed-momentum quartet
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace FourLeg
open Graft
variable {L : ℕ} [NeZero L] {Q P k l p q x y z u : Site L}
    {t a b c d ε : ℝ} {T U : Duet.Kernel L} {f : Site L → ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
variable {A B F G : Array4 L ℝ} {V W : Array4 L ℂ}
variable {R : Type} [AddCommMonoid R]
omit [NeZero L] in
theorem Symm.left (h : Symm A) (k l p q : Site L) : A l k p q = A k l p q := by
  change ab A k l p q = _;rw [h.1]
omit [NeZero L] in
theorem Symm.mid (h : Symm A) (k l p q : Site L) : A k p l q = A k l p q := by
  change bc A k l p q = _;rw [h.2.1]
omit [NeZero L] in
theorem Symm.right (h : Symm A) (k l p q : Site L) : A k l q p = A k l p q := by
  change cd A k l p q = _;rw [h.2.2]

theorem wave_sym (h : Symm A) (Q : Site L) : Symm (wave Q A) := by
  refine ⟨?_,?_,?_⟩
  · funext x y z u
    change wave Q A y x z u = wave Q A x y z u
    rw [wave_eq,wave_eq,←scan_ab]
    apply congrArg (scan Q)
    funext k l p q
    simp only [ab];rw [h.left k l p q];ring
  · funext x y z u
    change wave Q A x z y u = wave Q A x y z u
    rw [wave_eq,wave_eq,←scan_bc]
    apply congrArg (scan Q)
    funext k l p q
    simp only [bc];rw [h.mid k l p q];ring
  funext x y z u
  change wave Q A x y u z = wave Q A x y z u
  rw [wave_eq,wave_eq,←scan_cd]
  apply congrArg (scan Q)
  funext k l p q
  simp only [cd];rw [h.right k l p q];ring

omit [NeZero L] in
theorem Symm.realize (h : Symm V) : Quartet.symmetric V := by
  refine ⟨fun x => ⟨fun y z u => ?_,fun y z => ?_⟩,fun x y => ?_⟩
  · change V x y z u = cd V x y z u;rw [h.2.2]
  · change V x y z = bc V x y z;rw [h.2.1]
  change V x y = ab V x y;rw [h.1]

omit [NeZero L] in
theorem Symm.add (h : Symm A) (g : Symm B) : Symm (A+B) :=
  ⟨show ab A + ab B = _ by rw [h.1,g.1],show bc A + bc B = _ by rw [h.2.1,g.2.1],
    show cd A + cd B = _ by rw [h.2.2,g.2.2]⟩

omit [NeZero L] in
theorem Symm.sub (h : Symm A) (g : Symm B) : Symm (A-B) :=
  ⟨show ab A - ab B = _ by rw [h.1,g.1],show bc A - bc B = _ by rw [h.2.1,g.2.1],
    show cd A - cd B = _ by rw [h.2.2,g.2.2]⟩

end FourLeg
end Moat
