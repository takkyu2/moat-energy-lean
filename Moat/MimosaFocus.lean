module

public import Moat.MimosaPart
public import Moat.MimosaArm
public import Moat.MimosaCompare

/-! # Comparing the two axial gates with a common reference vector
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

variable {P Q : Bool × J → X → ℂ} {o : Bool}
def Parallel (P : Bool × J → X → ℂ) :=
  ∀ o, Apart (branch P o) (branch P (!o))
def focus (P : Bool × J → X → ℂ) (ha : 0 < a) (o : Bool) :=
  occ (branch P o) ∘ₗ resolve P ha


theorem focus_le (hp : Parallel P) (ha : 0 < a) (o : Bool) (v : Wave X) :
    ‖focus P ha o v‖^2 ≤ ‖v‖^2 :=
  operator (hp o).flip (fun u => by rw [layers P o,add_comm]) ha v

theorem complement (P : Bool × J → X → ℂ) (ha : 0 < a) (o : Bool) (v : Wave X) :
    (2:ℂ) • focus P ha o v + (2:ℂ) • focus P ha (!o) v =
      v + offset P ha v := by
  simp only [focus,LinearMap.comp_apply,←smul_add,←layers]
  have h : (a:ℂ) • resolve P ha v + occ P (resolve P ha v) = v := solution P v ha
  rw [offset,show occ P (resolve P ha v) = v - (a:ℂ) • resolve P ha v from
    eq_sub_of_add_eq' h]
  push_cast
  module

theorem joined (P : Bool × J → X → ℂ) (ha : 0 < a) (v w : Wave X) :
    2*‖occ P (resolve P ha v-w)‖^2 ≤
      ‖offset P ha v‖^2 + ‖v-(2:ℂ) • occ P w‖^2 := by
  have h : (2:ℂ) • occ P (resolve P ha v-w) = offset P ha v+(v-(2:ℂ) • occ P w) := by
    have he := complement P ha true v
    simp only [focus,LinearMap.comp_apply,←smul_add,←layers] at he
    rw [map_sub,smul_sub,he]
    module
  have ht := Skein.add_le (offset P ha v) (v-(2:ℂ) • occ P w)
  rw [←h,norm_smul,Complex.norm_ofNat] at ht
  linarith only [ht]

theorem near (hp : Parallel P) (ha : 0 < a) (o : Bool) (v w : Wave X) :
    2*‖focus P ha o v - occ (branch P o) w‖^2 ≤
      ‖offset P ha v‖^2 + ‖v-(2:ℂ) • occ P w‖^2 := by
  simp only [focus,LinearMap.comp_apply,←map_sub]
  have hu : ∀ u, occ P u = occ (branch P (!o)) u + occ (branch P o) u :=
    fun u => by rw [layers P o,add_comm]
  have hb : Apart (branch P (!o)) (branch P o) := (hp o).flip
  exact (mul_le_mul_of_nonneg_left (piece hb hu _) zero_le_two).trans (joined ..)

end Mimosa
end Moat
