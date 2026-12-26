module

public import Moat.MimosaBranch

/-! # A subfamily of commuting number operators
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Mimosa
open Moat.LocalTest Moat.Guard Moat.Dual Moat.Valve Moat.Sorrel
variable {X I J K : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K]
    {F G : I → X → ℂ} {B : J → X → ℂ} {C : K → X → ℂ} {a b e : ℝ}
    {v w : Wave X}
set_option maxHeartbeats 800000


def branch (P : Bool × J → X → ℂ) (o : Bool) (j : J) := P (o,j)

theorem layers (P : Bool × J → X → ℂ) (o : Bool) (v : Wave X) :
    occ P v = occ (branch P o) v + occ (branch P (!o)) v := by
  cases o <;> simp [occ_apply,Fintype.sum_prod_type,branch,add_comm]

theorem component (P : Bool × J → X → ℂ) (o : Bool) (v : Wave X) :
    localMass (branch P o) v ≤ localMass P v := by
  rw [←occ_mass,←occ_mass,layers P o,inner_add_right,Complex.add_re,occ_mass,occ_mass]
  exact le_add_of_nonneg_right (mass_nonneg ..)

theorem part_trace (P : Bool × J → X → ℂ) (o : Bool) :
    Guard.trace (branch P o) ≤ Guard.trace P := by
  rw [Guard.trace,Guard.trace,Fintype.sum_prod_type]
  exact single_le_sum (f:=fun i => ∑ j, weight (P (i,j)))
    (fun i _ => sum_nonneg fun _ _ => weight_nonneg _) (mem_univ o)

theorem partial_le (hs : Apart B C) (h : ∀ u, occ F u = occ B u + occ C u)
    (ha : 0 < a) (v : Wave X) :
    a^2*localMass B (resolve F ha v) ≤ localMass B v := by
  let u := resolve F ha v
  have hu : v = (a:ℂ) • u + occ F u := (solution F v ha).symm
  have hh : 0 ≤ (⟪occ B u,occ F u⟫_ℂ).re := by
    rw [h,inner_add_right,Complex.add_re,inner_norm_sq]
    exact add_nonneg (sq_nonneg _) (hs.cross u)
  have hc : (⟪u,occ B (occ F u)⟫_ℂ).re = (⟪occ F u,occ B u⟫_ℂ).re := by
    rw [occ_right,←occ_left,←Complex.conj_re,inner_conj_symm]
  have hd : (⟪occ F u,occ B u⟫_ℂ).re = (⟪occ B u,occ F u⟫_ℂ).re := by
    rw [←Complex.conj_re,inner_conj_symm]
  change a^2*localMass B u ≤ _
  conv => rhs;rw [hu]
  rw [←occ_mass,←occ_mass,map_add,map_smul,inner_add_left,inner_add_right,inner_add_right,
      inner_smul_left,inner_smul_left,inner_smul_right,inner_smul_right,Complex.conj_ofReal]
  simp only [Complex.add_re,Complex.re_ofReal_mul,hc,hd,occ_mass]
  linarith only [mass_nonneg B (occ F u),mul_nonneg ha.le hh]

end Mimosa
end Moat
