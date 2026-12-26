module

public import Moat.QuartetTrial

/-! # Three consecutive finite Fourier transforms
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
def paint (A : Triple (Site L)) (y z u : Site L) :=
  Duet.spread (fun q => Duet.canvas (fun l p => A l p q) y z) u

theorem paint_cube (A : Triple (Site L)) :
    cube (paint A) = 𝑽^3 * ∑ q, ∑ p, ∑ l, ‖A l p q‖^2 := by
  have he (y z : Site L) : Moat.weight (paint A y z) =
      𝑽 * ∑ q, ‖Duet.canvas (fun l p => A l p q) y z‖^2 := Duet.mass _
  rw [cube]
  simp only [square,he,←mul_sum]
  have hh (y : Site L) :
      (∑ z, ∑ q, ‖Duet.canvas (fun l p => A l p q) y z‖^2) =
        ∑ q, Moat.weight (Duet.canvas (fun l p => A l p q) y) := sum_comm
  simp_rw [hh]
  rw [sum_comm]
  have hl (q : Site L) :
      (∑ y, Moat.weight (Duet.canvas (fun l p => A l p q) y)) =
      𝑽^2 * ∑ p, ∑ l, ‖A l p q‖^2 := Duet.area _
  simp_rw [hl]
  rw [←mul_sum]
  ring

theorem paint_stencil (A : Quartet.Four (Site L)) (x : Site L) :
    stencil (fun x => paint (A x)) x = paint (stencil A x) := by
  funext y z u
  change stencil (fun x => Duet.spread (fun q => Duet.canvas (fun l p => A x l p q) y z)) x u = _
  rw [Duet.spread_stencil]
  apply congrArg (fun v => Duet.spread v u)
  funext q
  exact congrFun (congrFun (Duet.canvas_stencil (fun i l p => A i l p q) x) y) z

end FourLeg
end Moat
