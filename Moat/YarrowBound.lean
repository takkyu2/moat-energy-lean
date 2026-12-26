module

public import Moat.YarrowGuard
public import Moat.YarrowWeight

/-! # A two-creation bound that keeps the leading single-creation norm exact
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
omit [Fintype X] in
theorem line_pos (hw : ∀ i, 1 ≤ w i) {b : 𝑿 → ℝ} (hb : ∀ u, 0 ≤ b u) (V : 𝑽) :
    0 ≤ line w b V := by
  have hp i := zero_le_one.trans (hw i)
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hp i) (hp j)) (hb _)

omit [Fintype X] in
theorem front_pos (hw : ∀ i, 1 ≤ w i) (V : 𝑽) : 0 ≤ front w V :=
  line_pos hw (b:=fun u => ‖u‖^2) (fun _ => sq_nonneg _) _

theorem bound (hH : Canon H r) (hr : 1 ≤ r) (hr' : r ≤ 2) (hw : ∀ i, 1 ≤ w i)
    (P : I → 𝑿) (V : 𝑽) :
    ‖Cradle.test H P V‖^2 ≤ r*size P + 24*(net w (drift H P)+bill w 𝑮 V) := by
  have hn := net_nonneg (fun i => zero_lt_one.trans_le (hw i)) (drift H P)
  have hm : 0 ≤ Cradle.mass V := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have h₁ : 0 ≤ mid H w V := by rw [mid_eq hw];exact line_pos hw (mass_nonneg _) _
  have h₂ : 0 ≤ back H w V := by rw [back_eq hw];exact line_pos hw (twice_nonneg _) _
  have h₃ := mass_le hw V
  have h₄ : r^2 ≤ 4 := by nlinarith only [hr,hr']
  have h₅ := mul_le_mul_of_nonneg_right h₄ (show 0 ≤ net w (drift H P)+mid H w V+back H w V by positivity)
  refine (Cradle.bound hH hr hw one_pos le_rfl P V).trans ?_
  rw [bill_eq hw,Cradle.error,div_one]
  linarith only [h₅,h₃,mul_le_mul_of_nonneg_right h₄ hm,
    mul_le_mul_of_nonneg_right hr' (front_pos hw V),front_pos hw V]

def pair (H : I → X → ℂ) (V : 𝑽) := Cradle.test H 0 V

theorem pair_le (hH : Canon H r) (hr : 1 ≤ r) (hr' : r ≤ 2) (hw : ∀ i, 1 ≤ w i) (V : 𝑽) :
    ‖pair H V‖^2 ≤ 24*bill w 𝑮 V := by
  simpa only [pair,size,net,drift,Pi.zero_apply,map_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,mul_zero,sum_const_zero,zero_add] using bound hH hr hr' hw 0 V

end Yarrow
end Moat
