module

public import Moat.VerbenaLegs
public import Moat.SkeinBound

/-! # After transporting the three local moments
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

open Moat.LocalTest Moat.Aegis
variable {X : Type} [Fintype X] {A : Symbol L I}
    {U : Input L I (Wave X)} {H : Site L → X → ℂ}


theorem lower_field (g : X → ℂ) (A : Symbol L I) (U : Input L I (Wave X)) (j : Index L) :
    lower g (field A U j) = field A (fun y i => lower g (U y i)) j := by
  simp only [field_sum,map_sum,map_smul]

theorem weighted_mass (hd : 0 < d) (h : Regular d B 8 A)
    (U : Input L I (Wave X)) (H : Site L → X → ℂ) :
    (∑ j, burden d j*localMass (crop d j.1 H) (field A U j)) ≤
      4^8*B*∑ y, ∑ i, localMass (crop d y H) (U y i) := by
  have hh := sum_le_sum (s:=univ) fun z _ =>
    charge_one hd h (fun y i => lower (H z) (U y i)) z
  rw [sum_comm,←mul_sum,sum_comm (f:=fun z y => mask d (z-y)*∑ i, ‖lower (H z) (U y i)‖^2)]
    at hh
  simp only [mass_crop,mul_sum,lower_field,mul_assoc]
  simp only [mul_sum,mul_assoc] at hh
  conv => rhs;arg 2;ext y;rw [sum_comm]
  exact hh

theorem weighted_twice (hd : 0 < d) (h : Regular d B 10 A)
    (U : Input L I (Wave X)) (H : Site L → X → ℂ) :
    (∑ j, burden d j*Guard.twice (crop d j.1 H) (field A U j)) ≤
      4^10*B*∑ y, ∑ i, Guard.twice (crop d y H) (U y i) := by
  have hh := sum_le_sum (s:=univ) fun z _ => sum_le_sum (s:=univ) fun w _ =>
    charge_pair hd h (fun y i => lower (H w) (lower (H z) (U y i))) z w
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

def thrice (G : I → X → ℂ) (v : Wave X) :=
  ∑ i, Guard.twice G (lower (G i) v)

theorem thrice_crop (d : ℝ) (y : Site L) (H : Site L → X → ℂ) (v : Wave X) :
    thrice (crop d y H) v =
      ∑ z, ∑ w, ∑ b, mask d (z-y)*mask d (w-y)*mask d (b-y)*
        ‖lower (H b) (lower (H w) (lower (H z) v))‖^2 := by
  simp only [thrice,Guard.twice,lower_crop,map_smul,norm_smul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,sq_sqrt (Twill.mask_pos ..),mul_assoc]

theorem weighted_thrice (hd : 0 < d) (h : Regular d B 12 A)
    (U : Input L I (Wave X)) (H : Site L → X → ℂ) :
    (∑ j, burden d j*thrice (crop d j.1 H) (field A U j)) ≤
      4^12*B*∑ y, ∑ i, thrice (crop d y H) (U y i) := by
  have hh := sum_le_sum (s:=univ) fun z _ => sum_le_sum (s:=univ) fun w _ =>
    sum_le_sum (s:=univ) fun b _ =>
      charge_three hd h (fun y i => lower (H b) (lower (H w) (lower (H z) (U y i)))) z w b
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
