module

public import Moat.LagoonValue
public import Moat.MyrtleInput

/-! # Synthesis of the two axial envelopes from a guarded rear list
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Holly
open Moat.Flux Moat.Axial Moat.Mirror Moat.Skein
variable {L : ℕ} [NeZero L] {X I : Type} [Fintype X] [Fintype I]
    {Z : Finset (Site L)} {r : ℝ}
local notation "𝑱" => Bool × Label L
local notation "𝑿" => Wave X
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]


def restore (Z : Finset (Site L)) (T : Input L (Bool × Label L) E)
    (o : Bool) (ζ : Site L) := ∑ j, (Axial.pair Z j ζ:ℂ) • modes T ζ (o,j)

def offset (a : ℝ) (Z : Finset (Site L)) (T : Input L (Bool × Label L) E)
    (Y : Bool → Site L → E) (o : Bool) (ζ : Site L) :=
  ((2*a:ℝ):ℂ) • restore Z T o ζ - fourier (Y o) ζ

def mismatch (a : ℝ) (Z : Finset (Site L)) (T : Input L (Bool × Label L) E)
    (Y : Bool → Site L → E) := ∑ ζ, ∑ o, ‖offset a Z T Y o ζ‖^2

theorem synthesize (h : Pane.Frame r Z) (a : ℝ) (T : Input L (Bool × Label L) E)
    (Y : Bool → Site L → E) (o : Bool) (ζ : Site L) :
    offset a Z T Y o ζ = ∑ j, (Axial.pair Z j ζ:ℂ) •
      (((2*a:ℝ):ℂ) • modes T ζ (o,j) - Lagoon.test Z Y ζ (o,j)) := by
  simp only [offset,restore,Lagoon.test,smul_sub,sum_sub_distrib,smul_sum,
    smul_comm ((2*a:ℝ):ℂ)]
  congr 1
  simp only [smul_smul,← sq,← Complex.ofReal_pow,← sum_smul,← Complex.ofReal_sum,double_sum h,
    Complex.ofReal_one,one_smul]

theorem contraction (h : Pane.Frame r Z) (a : ℝ) (T : Input L (Bool × Label L) E)
    (Y : Bool → Site L → E) :
    mismatch a Z T Y ≤
    ∑ ζ, ∑ j, ‖((2*a:ℝ):ℂ) • modes T ζ j - Lagoon.test Z Y ζ j‖^2 := by
  refine sum_le_sum fun ζ _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun o _ => ?_
  rw [synthesize h]
  refine (Lagoon.dual _ _).trans ?_
  rw [double_sum h,one_mul]

omit [Fintype X] in
theorem mass (T : Input L (Bool × Label L) 𝑿) :
    (∑ ζ, ∑ j, ‖modes T ζ j‖^2) = raw T := by
  unfold raw modes
  rw [sum_comm, Finset.sum_comm (s:=univ) (t:=univ) (f:=fun y j => ‖T y j‖^2)]
  exact sum_congr rfl fun _ _ => Moat.parseval _

end Holly
end Moat
