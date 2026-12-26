module

public import Moat.SedgeLower

/-! # Cost and reproduction for a created test on one branch
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Sedge
open Moat.LocalTest Moat.Guard Moat.Dual Moat.Valve Moat.Mimosa
variable {X J M : Type} [Fintype X] [Fintype J] [Fintype M]
    {P Q : Bool × J → X → ℂ} {B C : J → X → ℂ}
    {g : X → ℂ} {v w : Wave X} {a b e : ℝ} {o : Bool}
local notation "𝑿" => Wave X
set_option maxHeartbeats 900000

def give (P : Bool × J → X → ℂ) (ha : 0 < a) (o : Bool)
    (B : J → X → ℂ) : Module.End ℂ 𝑿 :=
  ∑ j, raise (B j) ∘ₗ Mimosa.arm P ha (o,j)

theorem give_apply (P : Bool × J → X → ℂ) (ha : 0 < a) (o : Bool) (B : J → X → ℂ) (v : 𝑿) :
    give P ha o B v = ∑ j, raise (B j) (Mimosa.arm P ha (o,j) v) := by
  simp only [give,LinearMap.sum_apply,LinearMap.comp_apply]

theorem recover (P : Bool × J → X → ℂ) (ha : 0 < a) (o : Bool) (v : 𝑿) :
    give P ha o (branch P o) v = (√a:ℂ) • (v-Avens.residual P ha o v) := by
  rw [Avens.residual_apply,sub_sub_cancel]
  simp only [give_apply,Mimosa.arm,LinearMap.smul_apply,LinearMap.comp_apply,map_smul,
    Mimosa.focus,occ_apply,branch,smul_sum,Complex.ofReal_mul,Complex.ofReal_ofNat,
    smul_smul,mul_comm (√a:ℂ)]

theorem give_le (ht : Guard.trace P ≤ a) (ha : 0 < a) (o : Bool) (B : J → X → ℂ) (v : 𝑿) :
    ‖give P ha o B v‖^2 ≤ 3*Guard.trace B*‖v‖^2+2*localMass B v := by
  have h₁ := sum_le_sum (s:=univ) fun j _ => through ht ha o (B j) v
  rw [sum_comm,sum_add_distrib,←mul_sum,←sum_mul,←mul_sum] at h₁
  rw [give_apply]
  refine (Valve.created _ _).trans ?_
  have h₂ := mul_le_mul_of_nonneg_left (Mimosa.branch_le P ha o v) (trace_nonneg B)
  unfold Guard.trace localMass at *
  linarith only [h₁,h₂]

theorem sub (P : Bool × J → X → ℂ) (ha : 0 < a) (o : Bool)
    (B C : J → X → ℂ) (v : 𝑿) :
    give P ha o (B-C) v = give P ha o B v - give P ha o C v := by
  simp only [give_apply,raise_apply,Pi.sub_apply,map_sub,sub_smul,sum_sub_distrib]

theorem commute_give (ha : 0 < a) (o : Bool) (hp : ∀ k, overlap g (P k) = 0)
    (hb : ∀ j, overlap g (B j) = 0) (v : 𝑿) :
    lower g (give P ha o B v) = give P ha o B (lower g v) := by
  simp only [give_apply,map_sum,lower_raise,hb,zero_smul,add_zero,commute,
    leak,hp,sum_const_zero,sub_zero]

end Sedge
end Moat
