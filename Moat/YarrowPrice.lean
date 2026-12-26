module

public import Moat.YarrowPull
public import Moat.YarrowBound

/-! # Prices of the guarded tensor and of the uncontracted remainder
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Yarrow
open Moat.LocalTest Moat.Guard Moat.Cradle Moat.Myrtle
variable {X I : Type} [Fintype X] [Fintype I] {t r : ℝ}
    {H G : I → X → ℂ} {f : X → ℂ} {w : I → ℝ}
    {V : I → I → Wave X}
local notation "𝑿" => Wave X
local notation "𝑽" => I → I → 𝑿
set_option maxHeartbeats 900000

local notation "𝑮" => rowset w H
local notation "𝑷" => barrier 𝑮 f t
theorem line_le (hw : ∀ i, 1 ≤ w i) {P : Module.End ℂ (Wave X)} {a : ℝ}
    (h : ∀ v, strength G (P v) ≤ a*‖v‖^2) (V : 𝑽) :
    bill w G (alter P V) ≤ a*front w V := by
  have hp i := zero_le_one.trans (hw i)
  simp only [bill,line,front,alter,mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [mul_left_comm a]
  exact mul_le_mul_of_nonneg_left (h _) (mul_nonneg (hp i) (hp j))

theorem kept (hw : ∀ i, 1 ≤ w i) (ht : 1 ≤ t) (V : 𝑽) :
    bill w 𝑮 (alter 𝑷 V) ≤ 3*front w V := by
  have hh : 2/t^2 ≤ 2 := div_le_self (by norm_num) (one_le_pow₀ ht)
  apply line_le hw
  intro v
  rw [strength,add_assoc]
  exact (add_le_add (reduce _ _ _ v) (moments ht 𝑮 f v).1).trans (by
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg ‖v‖)])

theorem leftover (hw : ∀ i, 1 ≤ w i) (ht : 1 ≤ t) (V : 𝑽) :
    bill w 𝑮 (alter (lower f) (alter 𝑷 V)) ≤ (2/t^2)*front w V :=
  line_le (P:=lower f ∘ₗ 𝑷) hw (fun v => (moments ht 𝑮 f v).2) V

theorem small_net (hw : ∀ i, 1 ≤ w i) (ht : 1 ≤ t) (P : I → 𝑿) :
    net w (drift H (fun i => 𝑷 (P i))) ≤ (2/t^2)*∑ i, w i*‖P i‖^2 := by
  rw [drift_eq hw,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (twice_nonneg ..)).trans (moments ht 𝑮 f (P i)).1)
    (zero_le_one.trans (hw i))

theorem lowered (hH : Canon H r) (hr : 1 ≤ r) (hr' : r ≤ 2) (hw : ∀ i, 1 ≤ w i)
    (ht : 1 ≤ t) (hc : ∑ i, w i*‖Yarrow.contract H f V i‖^2 ≤ 16*front w V) :
    ‖lower f (pair H (alter 𝑷 V))‖^2 ≤ r*size (Yarrow.contract H f V) +
      (816/t^2)*front w V := by
  rw [pair,Yarrow.pull,contracted]
  refine (bound hH hr hr' hw _ _).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => reduce _ _ _ _) (zero_le_one.trans hr)
  exact (mul_le_mul_of_nonneg_left (add_le_add ((small_net (H:=H) (f:=f) hw ht _).trans
    (mul_le_mul_of_nonneg_left hc (by positivity))) (leftover (H:=H) (f:=f) hw ht V)) (by norm_num : (0:ℝ) ≤ 24)).trans_eq
    (by ring)

end Yarrow
end Moat
