module

public import Moat.YarrowCenter
public import Moat.YarrowError
public import Moat.YarrowPrice

/-! # Delete exceptional sites and retain the exact price of the two traces elsewhere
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

def sample (H : I → X → ℂ) (f : X → ℂ) (w : I → ℝ) (t : ℝ) (V : 𝑽)
    (S : Finset I) (x : I) :=
  if x ∈ S then 0 else pair H (alter (barrier (rowset w H) f t) V)

variable {S : Finset I} {x : I} {B : ℝ}

theorem residual (hH : Canon H r) (hr : 1 ≤ r) (hr' : r ≤ 2) (hw : ∀ i, 1 ≤ w i)
    (ht : 1 ≤ t) (hb : front w V ≤ B) (S : Finset I) (x : I) :
    ‖pair H V-sample H f w t V S x‖^2 ≤ 24*(
      4*t^2*(centerCost w f V + mid H w V) + 2*(mid H w V + back H w V) +
      (4/t^2)*front w V + if x ∈ S then B else 0) := by
  by_cases hx : x ∈ S
  · simp only [sample,ite_eq_left hx,sub_zero]
    refine (pair_le hH hr hr' hw V).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [bill_eq hw]
    have ha : 0 ≤ centerCost w f V := line_pos hw (fun _ => sq_nonneg _) _
    have hm : 0 ≤ mid H w V := by rw [mid_eq hw];exact line_pos hw (mass_nonneg _) _
    have hk : 0 ≤ back H w V := by rw [back_eq hw];exact line_pos hw (twice_nonneg _) _
    have hf := front_pos hw V
    linarith only [hb,hm,hk,show 0 ≤ 4/t^2*front w V by positivity,
      show 0 ≤ 4*t^2*(centerCost w f V + mid H w V) by positivity]
  simp only [sample,ite_eq_right hx,add_zero]
  exact error hH hr hr' hw ht V

theorem observation (hH : Canon H r) (hr : 1 ≤ r) (hr' : r ≤ 2) (hw : ∀ i, 1 ≤ w i)
    (ht : 1 ≤ t) (hc : ∀ j, Yarrow.contract H f V j = (r:ℂ) • traceAt V x j) (S : Finset I) :
    ‖lower f (sample H f w t V S x)‖^2 ≤
      r^3*size (traceAt V x) + (816/t^2)*front w V := by
  have he : size (Yarrow.contract H f V) = r^2*size (traceAt V x) := by
    simp only [size,hc,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,mul_sum]
  by_cases hx : x ∈ S
  · simp only [sample,ite_eq_left hx,map_zero,norm_zero]
    have hp : 0 ≤ size (traceAt V x) := sum_nonneg fun _ _ => sq_nonneg _
    have hf := front_pos hw V
    have hr₀ := zero_lt_one.trans_le hr
    norm_num
    positivity
  rw [sample,ite_eq_right hx]
  refine (lowered hH hr hr' hw ht (center hr hr' hw hc)).trans_eq ?_
  rw [he];ring

end Yarrow
end Moat
