module

public import Moat.TwillPeak

/-! # Stability of the inverse weight under near translations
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

theorem few (hd : 0 < d) (hk : ‖phase k v-1‖ ≤ d) (x : Site L) :
    ‖factor d k x‖ ≤ 2*‖factor d k (x+v)‖ := by
  have hg : factor d k x-factor d k (x+v) =
      ((1/d:ℝ):ℂ)*phase k x*(phase k v-1) := by
    unfold factor key
    rw [phase_add]
    ring
  have he := norm_sub_norm_le (factor d k x) (factor d k (x+v))
  rw [hg,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    phase_norm,mul_one,one_div] at he
  have hh := (inv_mul_le_iff₀ hd).mpr (by simpa only [mul_one] using hk :
    ‖phase k v-1‖ ≤ d*1)
  linarith only [he,hh,factor_min hd k (x+v)]

theorem near_mask (hu : 0 < u) (hu' : u ≤ 1) (hud : u ≤ d)
    (hv : v ∈ part L u) (z y : Site L) :
    mask d (z-y) ≤ 16*mask d (z-(y+v)) := by
  have hd := hu.trans_le hud
  obtain ⟨hx,hy⟩ := tiny hu hu' hv
  rw [phase_comm] at hx hy
  let t := z-(y+v)
  have he : ‖handle d t‖ ≤ 4*‖handle d (z-y)‖ := by
    simp only [handle,norm_mul]
    have h₁ := few hd (hx.trans (by linarith)) t
    have h₂ := few hd (hy.trans (by linarith)) t
    rw [show t+v = z-y by unfold t; abel] at h₁ h₂
    refine (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)).trans_eq ?_
    ring
  have ha := zero_lt_one.trans_le (weight_min hd t)
  have hb := zero_lt_one.trans_le (weight_min hd (z-y))
  rw [mask,mask,←one_div,←div_eq_mul_inv,div_le_div_iff₀ hb ha]
  unfold weight
  linarith only [pow_le_pow_left₀ (norm_nonneg _) he 2]

theorem many (hr : 0 < r) (hl : 20 ≤ r*L) :
    1 ≤ ((part L (1/(r*L))).card:ℝ)*(1024*r^2) := by
  have hp : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hu : 1/(r*L) ≤ 1/20 := one_div_le_one_div_of_le (by norm_num) hl
  have he := (part_bound (L:=L) (by positivity) hu).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 1024*r^2))
  unfold volume
  exact le_of_eq (by field_simp)

end Twill
end Moat
