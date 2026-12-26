module

public import Moat.BasilCells

/-! # A further annihilation through the normalized arm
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

def leak (P : Bool × J → X → ℂ) (ha : 0 < a) (g : X → ℂ) (v : 𝑿) :=
  ∑ i, overlap g (P i) • lower (P i) (resolve P ha v)

theorem leak_le (ht : trace P ≤ a) (ha : 0 < a) (g : X → ℂ) (v : 𝑿) :
    ‖leak P ha g v‖^2 ≤ weight g*‖v‖^2 := by
  have h₁ : (∑ i, ‖overlap g (P i)‖^2) ≤ weight g*a :=
    le_trans (sum_le_sum fun i _ => overlap_sq g (P i))
      (by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left ht (weight_nonneg _))
  have h₂ := mass_charge P (resolve P ha v) ha
  rw [solution] at h₂
  refine (Skein.dot _ _).trans ?_
  exact le_trans (mul_le_mul_of_nonneg_right h₁ (mass_nonneg _ _))
    (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left h₂ (weight_nonneg _))

theorem commute (P : Bool × J → X → ℂ) (ha : 0 < a) (g : X → ℂ) (v : 𝑿)
    (j : Bool × J) :
    lower g (Mimosa.arm P ha j v) =
      Mimosa.arm P ha j (lower g v - leak P ha g v) := by
  have he : lower g (resolve P ha v) = resolve P ha (lower g v - leak P ha g v) := by
    apply denom_injective P ha
    rw [solution,eq_sub_iff_add_eq]
    have hh := lower_denom P (d:=a) (resolve P ha v) g
    rw [solution] at hh
    exact hh.symm
  simp only [Mimosa.arm,LinearMap.smul_apply,LinearMap.comp_apply,map_smul,lower_comm g,he]

theorem through (ht : trace P ≤ a) (ha : 0 < a) (o : Bool) (g : X → ℂ) (v : 𝑿) :
    ∑ j, ‖lower g (Mimosa.arm P ha (o,j) v)‖^2 ≤
      2*‖lower g v‖^2+2*weight g*‖v‖^2 := by
  simp only [commute]
  refine (Mimosa.branch_le P ha o _).trans ?_
  rw [sub_eq_add_neg]
  apply (Skein.add_le ..).trans
  rw [norm_neg,mul_assoc (2:ℝ) (weight _)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (leak_le ht ha g v) zero_le_two)

end Sedge
end Moat
