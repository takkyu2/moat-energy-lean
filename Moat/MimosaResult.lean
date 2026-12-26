module

public import Moat.MimosaOpposite

/-! # The mixed-axis deficit in terms of the original directional records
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
set_option maxHeartbeats 1400000

variable {P Q : Bool × J → X → ℂ} {o : Bool}

theorem columns (Q : Bool × J → X → ℂ) (ha : 0 < a) (o : Bool) (x y z : Wave X) :
    ∑ j, ‖arm Q ha (o,j) ((x - (2:ℂ) • y) + (2:ℂ) • z)‖^2 ≤
      4*‖x‖^2 + 16*‖y‖^2 + 8*(∑ j, ‖arm Q ha (o,j) z‖^2) := by
  have hh (j : J) := Skein.add_le (arm Q ha (o,j) (x-(2:ℂ) • y))
    ((2:ℂ) • arm Q ha (o,j) z)
  have ht := sum_le_sum (s:=univ) fun j _ => hh j
  simp only [norm_smul,Complex.norm_ofNat,mul_pow,sum_add_distrib,←mul_sum] at ht
  have hx := Skein.add_le x (-((2:ℂ) • y))
  rw [←sub_eq_add_neg,norm_neg,norm_smul,Complex.norm_ofNat,mul_pow] at hx
  simp only [map_add (arm Q ha (o,_)) (x-(2:ℂ) • y),map_smul (arm Q ha (o,_)) (2:ℂ) z]
  linarith only [ht,branch_le Q ha o (x-(2:ℂ) • y),hx]

theorem result (hp : Parallel P) (hq : Parallel Q) (hs : Apart P Q)
    (hm : Match P Q v) (he : 0 < e) (ha : 0 < a)
    (ht : Guard.trace P + Guard.trace Q ≤ e^2*a) (o : Bool) (w : Wave X) :
    a*(∑ j, ‖arm Q ha (o,j) (v-(2:ℂ) • occ (branch P o) w)‖^2) ≤
      256*a*mixCost (branch P o) (branch P (!o)) w +
      104*Olive.slack P ha v + 76*a*‖v-(2:ℂ) • occ P w‖^2 +
      32*e*Valve.charge P a v := by
  have hh := columns Q ha o (v-(2:ℂ) • occ P w)
    (focus P ha (!o) v-occ (branch P (!o)) w) (focus P ha (!o) v)
  have heq :
      v-(2:ℂ) • occ P w - (2:ℂ) • (focus P ha (!o) v-occ (branch P (!o)) w) +
      (2:ℂ) • focus P ha (!o) v = v-(2:ℂ) • occ (branch P o) w := by
    rw [layers P o]
    module
  rw [heq] at hh
  have ho : a*‖offset P ha v‖^2 ≤ Olive.slack P ha v :=
    le_add_of_nonneg_right (mass_nonneg ..)
  have hy := mix_near (hp o) (layers P o) (resolve P ha v) w
  linarith only [opposite hp hq hs hm he ha ht o,ho,
    mul_le_mul_of_nonneg_left hh ha.le,mul_le_mul_of_nonneg_left hy ha.le,
    mul_le_mul_of_nonneg_left (joined P ha v w) ha.le,
    mul_le_mul_of_nonneg_left (near hp ha (!o) v w) ha.le]

end Mimosa
end Moat
