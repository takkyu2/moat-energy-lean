module

public import Moat.AtlasCauchy

/-! # An upper companion to the grid comparison by cell integration
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace Atlas
variable {B : ℕ} [NeZero B] {i j : ZMod B} {x y a b c d t u v w : ℝ}

theorem node_gap (i j : ZMod B) (h : i ≠ j) :
    step B ≤ |node i - node j| := by
  have hn : (i+center B).val ≠ (j+center B).val :=
    fun he => h (add_right_cancel (ZMod.val_injective B he))
  have hp := step_pos B
  rw [node,node,sub_sub_sub_cancel_right,←mul_sub,abs_mul,abs_of_pos hp]
  apply le_mul_of_one_le_right hp.le
  rcases hn.lt_or_gt with he | he
  · refine le_trans ?_ (neg_le_abs _)
    have hx : ((i+center B).val:ℝ)+1 ≤ (j+center B).val := by exact_mod_cast he
    linarith
  · refine le_trans ?_ (le_abs_self _)
    have hx : ((j+center B).val:ℝ)+1 ≤ (i+center B).val := by exact_mod_cast he
    linarith

theorem cell_unique (hi : x ∈ cell i) (hj : x ∈ cell j) : i = j := by
  by_contra h
  have : |node i - node j| < step B :=
    abs_lt.mpr ⟨by linarith [hi.2,hj.1],by linarith [hi.1,hj.2]⟩
  exact (node_gap i j h).not_gt this

theorem upper {F : ℝ → ℝ} {f : ZMod B → ℝ} (hF : Integrable F)
    (hp : ∀ x, 0 ≤ F x) (he : ∀ i, ∀ x ∈ cell i, f i ≤ F x) :
    step B * ∑ i, f i ≤ ∫ x, F x := by
  rw [←step_sum]
  refine integral_mono (integrable_finsetSum _ (fun i _ => step_int f i)) hF (fun x => ?_)
  unfold stepFn
  by_cases hx : ∃ i : ZMod B, x ∈ cell i
  · obtain ⟨i,hi⟩ := hx
    rw [sum_eq_single i,Set.indicator_of_mem hi]
    · exact he i x hi
    · exact fun j _ hj => Set.indicator_of_notMem (fun h => hj (cell_unique h hi)) _
    · simp
  · refine le_trans (le_of_eq (sum_eq_zero fun i _ => ?_)) (hp x)
    exact Set.indicator_of_notMem (fun h => hx ⟨i,h⟩) _

def outer (B : ℕ) (h : ℝ) (i : ZMod B) :=
  if h ≤ |node i| then 1 / (node i)^2 else 0

theorem outer_sum {h : ℝ} (hh : step B ≤ h) :
    step B * (∑ i : ZMod B, outer B h i) ≤ 5 * (π/h) := by
  have ht := (step_pos B).trans_le hh
  have hr := Contour.resolvent_integral (sq_pos_of_pos ht)
  rw [sqrt_sq ht.le] at hr
  rw [←hr,←integral_const_mul]
  refine upper ((Contour.resolvent_integrable (sq_pos_of_pos ht)).const_mul _) (fun x => by positivity)
    (fun i x hx => ?_)
  rw [outer]
  split
  · rename_i he
    have hp := ht.trans_le he
    have hu : |x| ≤ 2*|node i| := abs_le.mpr
      ⟨by linarith [hx.1,neg_le_abs (node i)],by linarith [hx.2,le_abs_self (node i)]⟩
    have hv := pow_le_pow_left₀ (abs_nonneg _) hu 2
    have hw := pow_le_pow_left₀ ht.le he 2
    rw [sq_abs,mul_pow,sq_abs] at hv
    rw [sq_abs] at hw
    have hi : 0 < node i ^ 2 := by rw [←sq_abs];positivity
    rw [←mul_div_assoc,div_le_div_iff₀ hi (by positivity)]
    linarith
  · positivity

end Atlas
end Moat
