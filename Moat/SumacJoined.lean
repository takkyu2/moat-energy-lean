module

public import Moat.SumacWeights
public import Moat.CoralMix

/-! # The weighted cost of the unconstrained inner creation
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Sumac
open Moat.Cradle
variable {X I : Type} [Fintype X] [Fintype I] {H : I → X → ℂ}
    {w : I → ℝ} {r e : ℝ} {f : I → Wave X} {V : I → I → Wave X}
    {T : I → I → I → Wave X}

set_option maxHeartbeats 900000
local notation "𝑴" => amount T
local notation "𝑺" => surface w T
local notation "𝑨" => front w V
local notation "𝑫" => net w (drift H f)
local notation "𝑭" => first H w T
local notation "𝑮" => second H w T
local notation "𝑯" => third H w T
local notation "𝑷" => mid H w V
local notation "𝑸" => back H w V
local notation "𝜌" => (1/e)
local notation "𝑹" => rest H f V T
local notation "𝑼" => joined H V T
local notation "𝑾" => joined H V (double T)


theorem raised_le (hH : Canon H r) (hr : 0 ≤ r) (hw : ∀ i, 1 ≤ w i) :
    front w (raised H T) ≤ r*𝑺+𝑭 := by
  have hp (i : I) := zero_lt_one.trans_le (hw i)
  rw [surface,first_eq,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hn : (∑ j, w j*net w (drift H (T i j))) ≤ mid H w (T i) := by
    refine sum_le_sum fun j _ => ?_
    rw [net,sum_comm,mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun l _ => ?_
    unfold drift row
    exact le_of_eq (by ring)
  refine le_trans (b:=w i*(r * front w (T i)+∑ j, w j*net w (drift H (T i j)))) ?_ ?_
  · unfold front
    simp only [mul_sum,←sum_add_distrib,raised]
    refine sum_le_sum fun j _ => ?_
    have hj := one hH hp (T i j)
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj (hp j).le) (hp i).le).trans ?_
    have hm : size (T i j) ≤ ∑ l, w l*‖T i j l‖^2 :=
      sum_le_sum fun l _ => le_mul_of_one_le_left (sq_nonneg _) (hw l)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hm hr) le_rfl) (hp j).le) (hp i).le).trans_eq ?_
    simp only [mul_assoc,←mul_sum]
    ring
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hn) (hp i).le).trans_eq (by ring)

theorem front_le (hH : Canon H r) (hr : 0 ≤ r) (hw : ∀ i, 1 ≤ w i) :
    front w 𝑼 ≤ 2*(𝑨+(r*𝑺+𝑭)) := by
  have hp (i : I) := zero_lt_one.trans_le (hw i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (raised_le (T:=T) hH hr hw)) zero_le_two)
  simp only [front,joined,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  exact (mul_le_mul_of_nonneg_left (Coral.sq_add _ _)
    (mul_pos (hp i) (hp j)).le).trans_eq (by ring)

end Sumac
end Moat
