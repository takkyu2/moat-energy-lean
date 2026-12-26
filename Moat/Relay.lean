module

public import Moat.MirrorBound

/-! # Returning a private creation to the original physical space
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Relay
open Moat.Mirror
variable {X I : Type} [Fintype X] [Fintype I] [Nonempty I] {r : ℝ}


def back (I : Type) [Fintype I] (r : ℝ) :=
  Lift.lift (Lift.back (rows₁ X)) ∘ₗ exitMap I r

def project (I : Type) [Fintype I] (r : ℝ) : Op I X :=
  record I r ∘ₗ back I r

def physical (I : Type) [Fintype I] (r : ℝ) (f : X → ℂ) :=
  Lift.pull (Lift.back (rows₂ I r)) (Lift.pull (Lift.back (rows₁ X)) f)

omit [Nonempty I] in
theorem pairing (r : ℝ) (v : Wave (Space I X)) (w : Wave X) :
    ⟪back I r v,w⟫_ℂ = ⟪v,record I r w⟫_ℂ := by
  simp only [back,LinearMap.comp_apply,exitMap,Lift.return_inner]
  rfl

theorem inverse (I : Type) [Fintype I] [Nonempty I] (hr : 1 < r) (v : Wave X) :
    back I r (record I r v) = v := by
  simp only [back,record,exitMap,enter,LinearMap.comp_apply,
    Lift.retract (ortho₂ I _ hr),Lift.retract (ortho₁ X)]

theorem orthogonal (hr : 1 < r) (v : Wave (Space I X)) (w : Wave X) :
    ⟪project I r v,record I r w⟫_ℂ = ⟪v,record I r w⟫_ℂ := by
  rw [←pairing,project,LinearMap.comp_apply,inverse I hr,pairing]

theorem decrease (hr : 1 < r) (v : Wave (Space I X)) :
    ‖project I r v‖ ≤ ‖v‖ := by
  rw [project,LinearMap.comp_apply,preserve I hr]
  exact (Lift.shrink (ortho₁ X) _).trans (Lift.shrink (ortho₂ I _ hr) _)

theorem redirect (hr : 1 < r) (i : I) (f : X → ℂ) (v : Wave (Space I X)) :
    project I r (raise (privateMode r i f) v) =
      project I r (raise (freeMode I r f) v) := by
  apply congrArg (record I r)
  apply Lift.inj
  intro w
  rw [pairing,pairing,raise_adj,raise_adj,private_lower hr,free_lower I hr]

theorem separate (hr : 1 < r) (i : I) (f g : X → ℂ) :
    overlap (physical I r f) (privateMode r i g) = overlap f g := by
  rw [physical,Lift.pull_back,privateMode,rows₂,Color.restore (supports hr _ _),
    Lift.pull_back,rows₁,Color.restore (a:=Color.flat Bool) (fun x _ => Color.flat_pos Bool true x)]

omit [Nonempty I] in
theorem remove (r : ℝ) (f : X → ℂ) (v : Wave (Space I X)) :
    lower f (back I r v) = back I r (lower (physical I r f) v) := by
  simp only [back,exitMap,LinearMap.comp_apply,Lift.lift_lower,physical]

theorem embed (I : Type) [Fintype I] [Nonempty I] (hr : 1 < r) (f : X → ℂ) (v : Wave X) :
    lower (physical I r f) (record I r v) = record I r (lower f v) := by
  simp only [physical,record,enter,LinearMap.comp_apply,Lift.embed_lower (ortho₂ I _ hr),
    Lift.embed_lower (ortho₁ X)]

end Relay
end Moat
