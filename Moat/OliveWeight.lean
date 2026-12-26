module

public import Moat.OliveDual

/-! # Occupation control on differences of spectator operators
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Olive
open LocalTest Guard Moat.Dual Valve
variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
    {a : ℝ} {F : I → X → ℂ} {G : J → X → ℂ}

open Moat.Sorrel
variable {b : ℝ} {T : Module.End ℂ (Wave X)}

def slack (F : I → X → ℂ) (ha : 0 < a) (v : Wave X) :=
  Valve.charge F a (offset F ha v)

theorem positive (F : I → X → ℂ) (ha : 0 < a) (v : Wave X) :
    0 ≤ slack F ha v := charge_nonneg _ ha.le _

theorem mass (F : I → X → ℂ) (ha : 0 < a) (v : Wave X) :
    localMass F v ≤ 3*a*‖v‖^2 + slack F ha v := by
  rw [slack,exact_credit,Valve.charge]
  linarith only [mul_nonneg (sq_nonneg a) (response_nonneg F ha v)]

theorem pull (h : ∀ v, ‖T v‖^2 ≤ b*‖v‖^2)
    (hl : ∀ i v, lower (F i) (T v) = T (lower (F i) v)) (v : Wave X) :
    localMass F (T v) ≤ b*localMass F v := by
  rw [localMass,localMass,mul_sum]
  exact sum_le_sum fun i _ => by rw [hl];exact h _

theorem contraction (h : ∀ v, ‖T v‖^2 ≤ ‖v‖^2)
    (hl : ∀ i v, lower (F i) (T v) = T (lower (F i) v)) (ha : 0 < a)
    (v w : Wave X) : price F a (T v) (T w) ≤ price F a v w := by
  have hh := pull (b:=1) (T:=T) (fun x => by rw [one_mul];exact h x) hl w
  rw [one_mul] at hh
  rw [price,price,←map_sub]
  exact add_le_add (mul_le_mul_of_nonneg_left (h _) ha.le) hh

theorem save (hs : Apart F G) (h : ∀ v, ‖T v‖^2 ≤ ‖v‖^2)
    (hl : ∀ i v, lower (F i) (T v) = T (lower (F i) v)) (ha : 0 < a) (v : Wave X) :
    4*a*Valve.budget F G ha (T v) + slack F ha v ≤ Valve.charge F a v := by
  let w := (a:ℂ) • resolve F ha v
  have he := (variational hs ha (T v) (T w)).trans (contraction h hl ha v w)
  have hm : a*Valve.budget F G ha (T v) ≤ price F a v w :=
    (le_add_of_nonneg_right (mul_nonneg ha.le (sq_nonneg _))).trans
      ((le_add_of_nonneg_right (mass_nonneg ..)).trans he)
  rw [← optimal F ha v,slack]
  exact add_le_add (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hm (by norm_num)) le_rfl

theorem commute (hl : ∀ i v, lower (F i) (T v) = T (lower (F i) v))
    (hu : ∀ i v, raise (F i) (T v) = T (raise (F i) v)) (ha : 0 < a) (v : Wave X) :
    offset F ha (T v) = T (offset F ha v) := by
  suffices he : resolve F ha (T v) = T (resolve F ha v) by rw [offset,offset,map_sub,map_smul,he]
  have hm (w : Wave X) : denominator F a (T w) = T (denominator F a w) := by
    simp only [denom_apply,occ_apply,hl,hu,map_add,map_smul,map_sum]
  apply denom_injective F ha
  rw [solution,hm,solution]

theorem transport (h : ∀ v, ‖T v‖^2 ≤ b*‖v‖^2)
    (hl : ∀ i v, lower (F i) (T v) = T (lower (F i) v))
    (hu : ∀ i v, raise (F i) (T v) = T (raise (F i) v)) (ha : 0 < a) (v : Wave X) :
    localMass F (T v) ≤ 3*a*‖T v‖^2 + b*slack F ha v := by
  refine (mass F ha (T v)).trans (add_le_add le_rfl ?_)
  rw [slack,slack,commute hl hu,Valve.charge,Valve.charge,mul_add,mul_left_comm b a]
  exact add_le_add (mul_le_mul_of_nonneg_left (h _) ha.le) (pull h hl _)

end Olive
end Moat
