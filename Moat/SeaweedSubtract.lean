module

public import Moat.ChiveBill

/-! # Extracting the two-creation reference from the joint test field
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Seaweed
open Moat.Verbena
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
theorem subtract {Y Y₀ : Site L → Site L → Site L → Wave X} :
    (combined H F (PairLog.coefficient σ Y) - cubic H (coeff σ T)) -
      combined H 0 (PairLog.coefficient σ Y₀) =
    combined H F (PairLog.coefficient σ (Y-Y₀)) - cubic H (coeff σ T) := by
  have hh (k p v : Site L) :
      PairLog.coefficient σ (Y-Y₀) k p v =
      PairLog.coefficient σ Y k p v - PairLog.coefficient σ Y₀ k p v := by
    simp only [PairLog.coefficient,PairLog.triple,Pi.sub_apply,smul_add,smul_sub]
    abel
  funext k
  simp only [Pi.sub_apply,combined,Skein.sumPut,Pi.zero_apply,zero_add,hh,map_add,map_sub,
    sum_add_distrib,sum_sub_distrib]
  abel

end Seaweed
end Moat
