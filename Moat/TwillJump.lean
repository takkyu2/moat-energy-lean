module

public import Moat.TwillShift

/-! # Control the translation of the inverse weight by the Fourier kernel of a frame
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Twill

open Moat.Chords Moat.Side
variable {L : ℕ} [NeZero L] {x y z k p q : Site L} {a b t d u r : ℝ}

open Moat.Cloud Moat.Pane
variable {Z : Finset (Site L)} {v : Site L}


theorem brick_jump (hp : 0 < (Z.card:ℝ)) (hj : Jump Z k d) (x y : Site L) :
    ‖brick Z x y‖ * ‖phase k (y-x)-1‖ ≤ d := by
  let Y := times Z k
  let f (w : Site L) := phase (x-y) w
  have he : Y.card = Z.card := times_card _ _
  have hh (S : Finset (Site L)) : ‖∑ w ∈ S, f w‖ ≤ (S.card:ℝ) :=
    (norm_sum_le ..).trans_eq (by simp [f])
  have hc : (Y \ (Y ∩ Z)).card = (Z \ Y).card ∧ (Z \ (Y ∩ Z)).card = (Z \ Y).card := by
    have hm := card_sdiff_add_card_inter Z Y
    rw [inter_comm Z Y] at hm
    rw [card_sdiff_of_subset inter_subset_left,card_sdiff_of_subset inter_subset_right]
    omega
  have ht : ‖(∑ w ∈ Y, f w) - ∑ w ∈ Z, f w‖ ≤ d*Z.card := by
    rw [←sum_sdiff (inter_subset_left (s₁:=Y) (s₂:=Z)),
      ←sum_sdiff (inter_subset_right (s₁:=Y) (s₂:=Z)),add_sub_add_right_eq_sub]
    refine (norm_sub_le ..).trans ((add_le_add (hh _) (hh _)).trans ?_)
    rw [hc.1,hc.2,←two_mul]
    exact hj
  have hs : ∑ w ∈ Y, f w = (∑ w ∈ Z, f w)*phase k (y-x) := by
    rw [show Y = Z.image (fun w => w-k) from rfl,sum_image
      (show Function.Injective (fun w : Site L => w-k) from fun _ _ h => sub_left_inj.mp h).injOn,
      sum_mul]
    exact sum_congr rfl fun w _ => by
      change phase (x-y) (w-k) = phase (x-y) w * _
      rw [sub_eq_add_neg w k,phase_add,phase_neg,phase_comm (x-y) k,←phase_neg,neg_sub]
  have hb : brick Z x y = (∑ w ∈ Z, f w)/Z.card := by
    rw [brick_phase]
    congr 1
    exact sum_congr rfl fun w _ => by rw [←phase_neg,←phase_add,←sub_eq_add_neg,phase_comm]
  rw [hs,←mul_sub_one,norm_mul] at ht
  rw [hb,norm_div,Complex.norm_natCast,div_mul_eq_mul_div,div_le_iff₀ hp]
  exact ht

theorem factor_shift (hd : 0 < d) (h : 128/(r*L) ≤ d) (hz : Frame r Z)
    (hj : Jump Z k (128/(r*L))) (x y z : Site L) :
    ‖brick Z x y‖ * ‖factor d k (z-y)‖ ≤ 2*‖factor d k (z-x)‖ := by
  have hg : factor d k (z-y)-factor d k (z-x) =
      ((1/d:ℝ):ℂ)*phase k (z-y)*(phase k (y-x)-1) := by
    unfold factor key
    rw [show z-x = z-y+(y-x) by abel,phase_add]
    ring
  have he := norm_sub_norm_le (factor d k (z-y)) (factor d k (z-x))
  rw [hg,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    phase_norm,mul_one,one_div] at he
  have hb := mul_le_mul_of_nonneg_left he (norm_nonneg (brick Z x y))
  rw [mul_sub,mul_left_comm _ d⁻¹] at hb
  have hh := (inv_mul_le_iff₀ hd).mpr (show ‖brick Z x y‖ * ‖phase k (y-x)-1‖ ≤ d*1 by
    rw [mul_one]; exact (brick_jump hz.pos hj x y).trans h)
  linarith only [hb,hh,factor_min hd k (z-x),
    mul_le_of_le_one_left (norm_nonneg (factor d k (z-x))) (brick_le hz.pos x y)]

theorem shift (hd : 0 < d) (h : 128/(r*L) ≤ d) (hz : Frame r Z)
    (x y z : Site L) :
    ‖brick Z x y‖^4*mask d (z-x) ≤ 16*mask d (z-y) := by
  have he : ‖brick Z x y‖^2*‖handle d (z-y)‖ ≤ 4*‖handle d (z-x)‖ := by
    simp only [handle,norm_mul]
    have h₁ := factor_shift hd h hz hz.2.2.2.1 x y z
    have h₂ := factor_shift hd h hz hz.2.2.2.2 x y z
    convert mul_le_mul h₁ h₂ (by positivity) (by positivity) using 1 <;> ring
  have ha := zero_lt_one.trans_le (weight_min hd (z-y))
  have hb := zero_lt_one.trans_le (weight_min hd (z-x))
  rw [mask,mask,←div_eq_mul_inv,←div_eq_mul_inv,div_le_div_iff₀ hb ha]
  unfold weight
  linarith only [pow_le_pow_left₀ (by positivity) he 2]

end Twill
end Moat
