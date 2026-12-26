module

public import Moat.SkeinRender
public import Moat.SkeinBound

/-! # The creation operator with physical kinetic momentum restored
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Skein

open Moat.Twill
variable {L : ℕ} [NeZero L] {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y z k p q : Site L} {a b d t B : ℝ} {n : ℕ}

variable {X : Type} [Fintype X] {H : Site L → X → ℂ}
    {F : Site L → Site L → Wave X} {V : Site L → Site L → Site L → Wave X}
    {r e : ℝ} {S : Finset (Site L)}

def sumPut (H : Site L → X → ℂ) (V : Site L → Wave X) :=
  ∑ p, put H p (V p)

def combined (H : Site L → X → ℂ) (F : Site L → Site L → Wave X)
    (V : Site L → Site L → Site L → Wave X) (k : Site L) :=
  sumPut H (fun p => F k p + sumPut H (V k p))

theorem formed (H : Site L → X → ℂ) (V : Site L → Wave X) :
    Cradle.form H (fun y => ∑ p, plane p y • V p) = sumPut H V := by
  simp only [Cradle.form,map_sum,map_smul,sumPut,put_apply]
  exact sum_comm

theorem linear (H : Site L → X → ℂ) (V : Site L → Site L → Wave X)
    (g : Site L → ℂ) :
    Cradle.form H (fun y => ∑ p, g p • V p y) = ∑ p, g p • Cradle.form H (V p) := by
  simp only [Cradle.form,map_sum,map_smul,smul_sum]
  exact sum_comm

theorem together (H : Site L → X → ℂ) (F : Site L → Site L → Wave X)
    (V : Site L → Site L → Site L → Wave X) (x y : Site L) :
    Cradle.pile H (one (render (pad F)) x) (two (render (bulk V)) x) y =
      ∑ k, plane k x • ∑ p, plane p y • (F k p + sumPut H (V k p)) := by
  have hw : two (render (bulk V)) x y = fun z => render (bulk V) (x,y-x,z-x) := rfl
  simp only [Cradle.pile,one,hw,render_one,render_two,linear,formed,
    smul_add,sum_add_distrib]

theorem synth_physical (H : Site L → X → ℂ) (F : Site L → Site L → Wave X)
    (V : Site L → Site L → Site L → Wave X) (x : Site L) :
    physical H (render (pad F)) (render (bulk V)) x = synth (combined H F V) x := by
  have hp := funext (together H F V x)
  rw [physical,Cradle.test,hp]
  simp only [synth,combined,linear,formed]

theorem physical_sum (H : Site L → X → ℂ) (F : Site L → Site L → Wave X)
    (V : Site L → Site L → Site L → Wave X) :
    (∑ k, ‖combined H F V k‖^2) =
      ∑ x, ‖physical H (render (pad F)) (render (bulk V)) x‖^2 := by
  simp_rw [synth_physical,synth_parseval]

theorem mode_value (H : Site L → X → ℂ) (F : Site L → Site L → Wave X)
    (V : Site L → Site L → Site L → Wave X) (k : Site L) (u : Wave X) :
    (⟪combined H F V k,u⟫_ℂ).re =
      (∑ p, (⟪F k p,remove H p u⟫_ℂ).re) +
        ∑ p, ∑ q, (⟪V k p q,remove H q (remove H p u)⟫_ℂ).re := by
  simp only [combined,sumPut,sum_inner,put_adj,inner_add_left,
    Complex.re_sum,Complex.add_re,sum_add_distrib]

end Skein
end Moat
