module

public import Moat.SkeinLegs
public import Moat.AegisWindow

/-! # Transport of the actual local annihilation moments
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Skein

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

theorem weighted_mass (hd : 0 < d) (h : Regular d B 6 A)
    (U : Input L I (Wave X)) (H : Site L → X → ℂ) :
    (∑ j, burden d j*localMass (crop d j.1 H) (field A U j)) ≤
      4^6*B*∑ y, ∑ i, localMass (crop d y H) (U y i) := by
  have hh := sum_le_sum (s:=univ) fun z _ =>
    charge_one hd h (fun y i => lower (H z) (U y i)) z
  rw [sum_comm,←mul_sum,sum_comm (f:=fun z y => mask d (z-y)*∑ i, ‖lower (H z) (U y i)‖^2)]
    at hh
  simp only [mass_crop,mul_sum,lower_field,mul_assoc]
  simp only [mul_sum,mul_assoc] at hh
  conv => rhs;arg 2;ext y;rw [sum_comm]
  exact hh

theorem weighted_twice (hd : 0 < d) (h : Regular d B 8 A)
    (U : Input L I (Wave X)) (H : Site L → X → ℂ) :
    (∑ j, burden d j*Guard.twice (crop d j.1 H) (field A U j)) ≤
      4^8*B*∑ y, ∑ i, Guard.twice (crop d y H) (U y i) := by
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

end Skein
end Moat
