module

public import Moat.SprigMove

/-! # Full kinetic charge of attaching one particle to a trimer
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Sprig
open Moat.Graft Moat.Bath
variable {X : Type} [Fintype X] {V : Pair X} {T : Triple X}
    {B R : ℕ} [NeZero B] {x y : Site B} {t n a b d g h v : ℝ}


open Moat.Quartet
variable {m : X → ℂ} {f : Pair X} {U : Triple X} {H J E S D C : ℝ}
variable {f : Pair (Site B)} {T : Triple (Site B)} {m : Site B → ℂ}
    {A : Four (Site B)}

def toll (t D H S E : ℝ) := 2304*t^2*D*H+576*t^2*S*E

theorem move (hm : ∀ i, ‖m i‖ = t) (hg : stencil m x = 0)
    (hf : Sym f) (hw : ∀ i, weight (f i) ≤ S)
    (hd : ∀ y, adjacent x y → weight (f y - f x) ≤ D)
    (ht : Sym3 T) (hs : ∀ i, square (T i) ≤ H) (he : square (stencil T x) ≤ E) :
    cube (stencil (four m f T) x) ≤ toll t D H S E := by
  have hi : stencil (four m f T) x =
      -(stencil (row m f T) x + orbit (stencil (branch m f T) x)) := by
    funext j k l
    simp only [stencil,four,orbit,Pi.neg_apply,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [hi,neg]
  refine (add _ _).trans ?_
  unfold toll
  linarith only [leading hm hg hd ht hs,rotate (stencil (branch m f T) x),side hm hf hw hd hs he]

theorem twice (hm : ∀ i, ‖m i‖ = t) (hg : ∀ x, stencil m x = 0)
    (hf : Sym f) (hw : ∀ i, weight (f i) ≤ S)
    (hd : ∀ x y, adjacent x y → weight (f y - f x) ≤ D)
    (ht : Sym3 T) (hs : ∀ i, square (T i) ≤ H) (he : ∀ x, square (stencil T x) ≤ E) (x : Site B) :
    cube (stencil (stencil (four m f T)) x) ≤ 24*toll t D H S E :=
  transfer (fun y _ => move hm (hg y) hf hw (hd y) ht hs (he y))
    (move hm (hg x) hf hw (hd x) ht hs (he x))

end Sprig
end Moat
