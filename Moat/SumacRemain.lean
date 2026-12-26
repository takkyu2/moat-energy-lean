module

public import Moat.SumacWeights
public import Moat.CoralMix

/-! # At least one annihilation remains on every coefficient in the remainder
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


omit [Fintype X] in
theorem row_short (hw : ∀ i, 1 ≤ w i) (V : I → I → Wave X) : Cradle.mass V ≤ front w V := by
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_mul_of_one_le_of_one_le (hw i) (hw j))

theorem remainder (hH : Canon H r) (hr : 1 ≤ r) (hw : ∀ i, 1 ≤ w i) :
    net w 𝑹 ≤ 2*(𝑫 + (r*𝑷 + 2*r^2*𝑭 + 2*r*𝑭 + 6*r^2*(𝑸+𝑮+𝑯))) := by
  have hp (i : I) := zero_lt_one.trans_le (hw i)
  have hr₀ := zero_lt_one.trans_le hr
  have hh (i j : I) := Cradle.bound hH hr hw zero_lt_one le_rfl (row H V i j) (slice H T i j)
  simp only [mul_one,div_one,Cradle.error] at hh
  unfold net mid first second third
  rw [Cradle.back]
  simp only [mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have ha := div_pos (hp i) (hp j)
  let W := row H V i j
  let A := slice H T i j
  have hs : size W ≤ ∑ l, w l*‖W l‖^2 :=
    sum_le_sum fun l _ => le_mul_of_one_le_left (sq_nonneg _) (hw l)
  have hx := (hh i j).trans (add_le_add
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hs hr₀.le)
      (mul_le_mul_of_nonneg_left (row_short hw A) (by positivity))) le_rfl) le_rfl)
  have he := (Coral.sq_add (drift H f i j) (Cradle.test H W A)).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hx) zero_le_two)
  refine (mul_le_mul_of_nonneg_left he ha.le).trans_eq ?_
  dsimp only [W,A]
  simp only [←mul_sum]
  ring

end Sumac
end Moat
