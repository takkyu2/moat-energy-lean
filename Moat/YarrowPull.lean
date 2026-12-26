module

public import Moat.CradleBound

/-! # The contact contraction when the two created particles are moved past a lowering
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Yarrow
open Moat.Cradle
variable {X I : Type} [Fintype X] [Fintype I] {t r : ℝ}
    {H G : I → X → ℂ} {f : X → ℂ} {w : I → ℝ}
    {V : I → I → Wave X}
local notation "𝑿" => Wave X
local notation "𝑽" => I → I → 𝑿
set_option maxHeartbeats 900000

def contract (H : I → X → ℂ) (f : X → ℂ) (V : 𝑽) (j : I) :=
  ∑ i, overlap f (H i) • (V i j + V j i)

def alter (P : Module.End ℂ (Wave X)) (V : 𝑽) (i j : I) := P (V i j)

theorem contracted (H : I → X → ℂ) (f : X → ℂ) (P : Module.End ℂ (Wave X)) (V : 𝑽) :
    contract H f (alter P V) = fun j => P (contract H f V j) := by
  funext j
  simp only [contract,alter,map_sum,map_smul,map_add]

theorem pull (H : I → X → ℂ) (f : X → ℂ) (V : 𝑽) :
    lower f (Cradle.test H 0 V) =
      Cradle.test H (contract H f V) (alter (lower f) V) := by
  simp only [Cradle.test,Cradle.form,pile,Pi.zero_apply,zero_add,map_sum,
    lower_raise,map_add,map_smul,contract,alter,smul_add,sum_add_distrib]
  rw [sum_comm (f:=fun i j => overlap f (H i) • raise (H j) (V i j))]
  abel

theorem difference (H : I → X → ℂ) (V Z : 𝑽) :
    Cradle.test H 0 V - Cradle.test H 0 Z = Cradle.test H 0 (V-Z) := by
  simp only [Cradle.test,Cradle.form,pile,Pi.zero_apply,zero_add,Pi.sub_apply,map_sub,
    sum_sub_distrib]

end Yarrow
end Moat
