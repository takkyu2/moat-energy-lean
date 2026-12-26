module

public import Moat.ChiveThree
public import Moat.VerbenaMoments

/-! # Local annihilation moments from fiber estimates with three free momenta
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

open Moat.Skein (Ax strip loss loss_pos price shift_price negative negative_eq negative_pair in_valid)
variable {A : Symbol L I}


open Moat.LocalTest Moat.Aegis
variable {X : Type} [Fintype X]
theorem wide_charge_zero (hd : 0 < d) (h : Wide d B 6 A) (T : Input L I E) :
    (∑ j, burden d j*‖field A T j‖^2) ≤ 4^6*B*∑ y, ∑ i, ‖T y i‖^2 := by
  have he := wide_weighted (N:=[]) hd (out_valid L) (by simp) h T
  change debit d (positive L) [] A T ≤ 4^6*B*price d [] T at he
  simpa only [debit,price,positive_eq,loss,List.map_nil,List.prod_nil,one_mul,mul_one,burden]
    using he

theorem wide_charge_one (hd : 0 < d) (h : Wide d B 8 A) (T : Input L I E) (z : Site L) :
    (∑ j, burden d j*mask d (z-j.1)*‖field A T j‖^2) ≤
      4^8*B*∑ y, mask d (z-y)*∑ i, ‖T y i‖^2 := by
  have he := wide_weighted hd (out_valid L) (in_valid z) h T
  change debit d (positive L) (negative z) A T ≤ 4^8*B*price d (negative z) T at he
  simpa only [debit,price,positive_eq,negative_eq,burden] using he

theorem wide_charge_pair (hd : 0 < d) (h : Wide d B 10 A) (T : Input L I E) (z w : Site L) :
    (∑ j, burden d j*(mask d (z-j.1)*mask d (w-j.1))*‖field A T j‖^2) ≤
      4^10*B*∑ y, (mask d (z-y)*mask d (w-y))*∑ i, ‖T y i‖^2 := by
  have hn : ∀ u ∈ negative z ++ negative w, Ax u.1 := by
    intro u hu
    exact (List.mem_append.mp hu).elim (in_valid z _) (in_valid w _)
  have he := wide_weighted hd (out_valid L) hn h T
  change debit d (positive L) _ A T ≤ 4^10*B*price d _ T at he
  simpa only [debit,price,positive_eq,negative_pair,burden] using he

theorem wide_charge_three (hd : 0 < d) (h : Wide d B 12 A) (T : Input L I E) (z w v : Site L) :
    (∑ j, burden d j*(mask d (z-j.1)*mask d (w-j.1)*mask d (v-j.1))*‖field A T j‖^2) ≤
      4^12*B*∑ y, (mask d (z-y)*mask d (w-y)*mask d (v-y))*∑ i, ‖T y i‖^2 := by
  have hn : ∀ u ∈ negative z ++ negative w ++ negative v, Ax u.1 := by
    intro u hu
    exact (List.mem_append.mp hu).elim
      (fun h => (List.mem_append.mp h).elim (in_valid z _) (in_valid w _)) (in_valid v _)
  have he := wide_weighted hd (out_valid L) hn h T
  change debit d (positive L) _ A T ≤ 4^12*B*price d _ T at he
  simpa only [debit,price,positive_eq,negative_three,burden] using he

theorem wide_weighted_mass (hd : 0 < d) (h : Wide d B 8 A)
    (U : Input L I (Wave X)) (H : Site L → X → ℂ) :
    (∑ j, burden d j*localMass (crop d j.1 H) (field A U j)) ≤
      4^8*B*∑ y, ∑ i, localMass (crop d y H) (U y i) := by
  have hh := sum_le_sum (s:=univ) fun z _ =>
    wide_charge_one hd h (fun y i => lower (H z) (U y i)) z
  rw [sum_comm,←mul_sum,sum_comm (f:=fun z y => mask d (z-y)*∑ i, ‖lower (H z) (U y i)‖^2)]
    at hh
  simp only [mass_crop,mul_sum,lower_field,mul_assoc]
  simp only [mul_sum,mul_assoc] at hh
  conv => rhs;arg 2;ext y;rw [sum_comm]
  exact hh

theorem wide_weighted_twice (hd : 0 < d) (h : Wide d B 10 A)
    (U : Input L I (Wave X)) (H : Site L → X → ℂ) :
    (∑ j, burden d j*Guard.twice (crop d j.1 H) (field A U j)) ≤
      4^10*B*∑ y, ∑ i, Guard.twice (crop d y H) (U y i) := by
  have hh := sum_le_sum (s:=univ) fun z _ => sum_le_sum (s:=univ) fun w _ =>
    wide_charge_pair hd h (fun y i => lower (H w) (lower (H z) (U y i))) z w
  simp only [twice_crop,mul_sum,lower_field,mul_assoc]
  simp only [mul_sum,mul_assoc] at hh
  have move {J : Type} [Fintype J] (F : J → Site L → Site L → ℝ) :
      (∑ j, ∑ z, ∑ w, F j z w) = ∑ z, ∑ w, ∑ j, F j z w := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [move (J:=Index L)]
  conv => rhs;arg 2;ext y;rw [move (J:=I)]
  conv => rhs;rw [move (J:=Site L)]
  exact hh

theorem wide_weighted_thrice (hd : 0 < d) (h : Wide d B 12 A)
    (U : Input L I (Wave X)) (H : Site L → X → ℂ) :
    (∑ j, burden d j*thrice (crop d j.1 H) (field A U j)) ≤
      4^12*B*∑ y, ∑ i, thrice (crop d y H) (U y i) := by
  have hh := sum_le_sum (s:=univ) fun z _ => sum_le_sum (s:=univ) fun w _ =>
    sum_le_sum (s:=univ) fun b _ =>
      wide_charge_three hd h (fun y i => lower (H b) (lower (H w) (lower (H z) (U y i)))) z w b
  simp only [thrice_crop,mul_sum,lower_field,mul_assoc]
  simp only [mul_sum,mul_assoc] at hh
  have move {J : Type} [Fintype J] (F : J → Site L → Site L → Site L → ℝ) :
      (∑ j, ∑ z, ∑ w, ∑ b, F j z w b) = ∑ z, ∑ w, ∑ b, ∑ j, F j z w b := by
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [move (J:=Index L)]
  conv => rhs;arg 2;ext y;rw [move (J:=I)]
  conv => rhs;rw [move (J:=Site L)]
  exact hh

end Verbena
end Moat
