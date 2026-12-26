module

public import Moat.VerbenaNormal
public import Moat.VerbenaRender
public import Moat.GinkgoKinetic

/-! # The physical test is the Fourier synthesis of the joint creation test
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Verbena

open Moat.Twill
variable {L : ℕ} [NeZero L] {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y z k p q : Site L} {a b d t B : ℝ} {n : ℕ}

variable {X : Type} [Fintype X] {H : Site L → X → ℂ}
    {F : Site L → Site L → Wave X} {V : Site L → Site L → Site L → Wave X}
    {T : Site L → Site L → Site L → Site L → Wave X} {r e : ℝ}


open Moat.Skein (sumPut combined put pad)
open Moat.Ginkgo (cubic)
set_option maxHeartbeats 800000

def joint (H : Site L → X → ℂ) (F : Site L → Site L → Wave X)
    (V : Site L → Site L → Site L → Wave X) (T : Four L (Wave X)) :=
  combined H F V + cubic H T

theorem separate (H : Site L → X → ℂ) (W V : Skein.Index L → Wave X)
    (T : Index L → Wave X) (x : Site L) :
    physical H W V T x = Skein.physical H W V x +
      Cradle.form H (fun y => Cradle.form H (fun z => Cradle.form H (three T x y z))) := by
  simp only [physical,Skein.physical,Sumac.build,Sumac.pack,Cradle.test,Cradle.pile,
    Cradle.form,map_add,sum_add_distrib,add_assoc]

theorem last_form (H : Site L → X → ℂ) (T : Four L (Wave X)) (x y z : Site L) :
    Cradle.form H (three (render (bulk T)) x y z) =
      ∑ k, plane k x • ∑ p, plane p y • ∑ q, plane q z • sumPut H (T k p q) := by
  have ht : three (render (bulk T)) x y z =
      fun l => render (bulk T) (x,y-x,z-x,l-x) := rfl
  simp only [ht,render_three,Skein.linear,Skein.formed]

theorem synth_physical (H : Site L → X → ℂ) (F : Site L → Site L → Wave X)
    (V : Site L → Site L → Site L → Wave X) (T : Four L (Wave X)) (x : Site L) :
    physical H (Skein.render (pad F)) (Skein.render (Skein.bulk V)) (render (bulk T)) x =
      synth (joint H F V T) x := by
  rw [separate,Skein.synth_physical]
  simp only [last_form,Skein.linear,Skein.formed,synth,joint,Pi.add_apply,smul_add,
    sum_add_distrib,cubic,sumPut,map_sum]

theorem physical_sum (H : Site L → X → ℂ) (F : Site L → Site L → Wave X)
    (V : Site L → Site L → Site L → Wave X) (T : Four L (Wave X)) :
    (∑ k, ‖joint H F V T k‖^2) =
      ∑ x, ‖physical H (Skein.render (pad F)) (Skein.render (Skein.bulk V)) (render (bulk T)) x‖^2 := by
  simp_rw [synth_physical,synth_parseval]

end Verbena
end Moat
