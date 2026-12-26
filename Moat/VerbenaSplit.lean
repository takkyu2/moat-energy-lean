module

public import Moat.VerbenaPhysical
public import Moat.VerbenaDispersion
public import Moat.GinkgoWeight

/-! # Physical energy weight for the joint test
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

open Moat.Skein (pad singleSum tripleSum raw single pair combined)
open Moat.Ginkgo (cubic)
variable {J K : Type} [Fintype J] [Fintype K]
    {A : Skein.Symbol L I} {C : Skein.Symbol L J} {G : Symbol L K}
    {U : Input L I (Wave X)} {R : Input L J (Wave X)} {Q : Input L K (Wave X)}
    {D M σ : ℝ}
set_option maxHeartbeats 1100000

open Moat.Skein (shiftF shiftV directPrice)
open Moat.Ginkgo (coeff weightedSum)
open Moat.Chords


def shiftT (T : Four L E) (k p q l : Site L) :=
  (g (momentum k):ℂ) • T k p q l

omit [Fintype X] in
theorem last_build (ht : build G Q = bulk T) :
    build (dispersive last G) Q = bulk (shiftT T) := by
  funext w
  rw [dispersive_build,ht]
  rfl

theorem shifted (H : Site L → X → ℂ) (F : Site L → Site L → Wave X)
    (V : Site L → Site L → Site L → Wave X) (T : Four L (Wave X)) (k : Site L) :
    joint H (shiftF F) (shiftV V) (shiftT T) k = (g (momentum k):ℂ) • joint H F V T k := by
  simp only [joint,Pi.add_apply,Skein.shifted,cubic,shiftT,map_smul,smul_sum,smul_add]

theorem split (a : ℝ) (H : Site L → X → ℂ) (F : Site L → Site L → Wave X)
    (V : Site L → Site L → Site L → Wave X) (T : Four L (Wave X)) :
    PairLog.expense a (joint H F V T) =
      (∑ k, ‖joint H F V T k‖^2)+a*∑ k, ‖joint H (shiftF F) (shiftV V) (shiftT T) k‖^2 := by
  simp only [PairLog.expense,shifted,norm_smul,Complex.norm_real,Real.norm_eq_abs,height,
    mul_pow,add_mul,one_mul,mul_assoc,mul_sum,sum_add_distrib]

theorem four_price (a σ : ℝ) (T : Four L E) :
    weightedSum a σ T =
      6*(fourSum (-coeff σ T)+a*fourSum (shiftT (-coeff σ T))) := by
  simp only [weightedSum,Ginkgo.total,fourSum,shiftT,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,height,mul_pow,add_mul,one_mul,mul_assoc,mul_sum,sum_add_distrib,
    mul_add,Pi.neg_apply,norm_neg]

theorem negative (H : Site L → X → ℂ) (F : Site L → Site L → Wave X)
    (V : Site L → Site L → Site L → Wave X) (T : Four L (Wave X)) :
    combined H F V - cubic H T = joint H F V (-T) := by
  funext k
  simp only [joint,Pi.sub_apply,Pi.add_apply,cubic,Pi.neg_apply,map_neg,sum_neg_distrib,
    sub_eq_add_neg]

omit [Fintype X] in
theorem reflected (ht : build G Q = bulk T) :
    build (fun w i => -1*G w i) Q = bulk (-T) := by
  funext w
  have h := congrFun ht w
  simp only [build,bulk] at h
  simp only [build,bulk,neg_one_mul,neg_smul,sum_neg_distrib,Pi.neg_apply,h]

end Verbena
end Moat
