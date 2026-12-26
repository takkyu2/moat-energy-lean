module

public import Moat.YarrowBound
public import Moat.YarrowPull

/-! # Loss of enforcing a center-dependent occupation guard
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
theorem diff_sq (u v : 𝑿) : ‖u-v‖^2 ≤ 2*‖u‖^2+2*‖v‖^2 := by
  simpa only [sub_eq_add_neg,norm_neg] using Skein.add_le u (-v)

theorem cost (ht : 1 ≤ t) (G : I → X → ℂ) (f : X → ℂ) (v : 𝑿) :
    strength G (v-barrier G f t v) ≤
      4*t^2*(‖lower f v‖^2+localMass G v) +
      2*(localMass G v+twice G v) + (4/t^2)*‖v‖^2 := by
  let u := barrier G f t v
  have h₁ : localMass G (v-u) ≤ 2*localMass G v+2*localMass G u := by
    simp only [localMass,map_sub,mul_sum,←sum_add_distrib]
    exact sum_le_sum fun _ _ => diff_sq ..
  have h₂ : twice G (v-u) ≤ 2*twice G v+2*twice G u := by
    simp only [twice,map_sub,mul_sum,←sum_add_distrib]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => diff_sq ..
  have h₃ := (moments ht G f v).1
  have h₄ := close G f t v
  rw [strength,norm_sub_rev]
  dsimp only [u] at h₁ h₂
  simp only [div_eq_mul_inv] at h₃ ⊢
  linarith only [h₁,h₂,h₃,h₄]

def centerCost (w : I → ℝ) (f : X → ℂ) (V : 𝑽) :=
  line w (fun v => ‖lower f v‖^2) V

theorem error (hH : Canon H r) (hr : 1 ≤ r) (hr' : r ≤ 2) (hw : ∀ i, 1 ≤ w i)
    (ht : 1 ≤ t) (V : 𝑽) :
    ‖pair H V-pair H (alter 𝑷 V)‖^2 ≤ 24*(
      4*t^2*(centerCost w f V + mid H w V) + 2*(mid H w V + back H w V) +
      (4/t^2)*front w V) := by
  rw [pair,pair,difference]
  refine (pair_le hH hr hr' hw _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [mid_eq hw,back_eq hw]
  have hp i := zero_le_one.trans (hw i)
  simp only [bill,line,centerCost,Pi.sub_apply,alter,front,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ =>
    (mul_le_mul_of_nonneg_left (cost ht 𝑮 f (V i j)) (mul_nonneg (hp i) (hp j))).trans_eq ?_
  ring

end Yarrow
end Moat
