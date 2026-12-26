module

public import Moat.TwillShift
public import Moat.ValveSpatial

/-! # Uniform domination by the same mesh that controls the seed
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

theorem dominate (h : Frame r (pieces L r)) (hl : 20 ≤ r*L)
    (hd : 1/(r*L) ≤ d) (z y : Site L) :
    mask d (z-y) ≤ 2^32 * ∑ x, mask d (z-x)*Axial.window (pieces L r) x y := by
  let P := Axial.window (pieces L r)
  let B := part L (1/(r*L))
  have hr := h.1
  have hu : 0 < 1/(r*L) := by positivity
  have hu' : 1/(r*L) ≤ 1 := (div_le_one (by positivity : 0 < r*L)).mpr (by linarith)
  have hs (v : Site L) (hv : v ∈ B) :
      1024*r^2 * mask d (z-y) ≤ 2^32 * (mask d (z-(y+v))*P (y+v) y) := by
    have hm := near_mask hu hu' hd hv z y
    have hw := near_window h hv y
    have he := mul_le_mul hm hw (by positivity : 0 ≤ r^2/262144)
      (mul_nonneg (by norm_num) (mask_pos ..))
    unfold P
    linarith only [he]
  have hm := le_mul_of_one_le_left (mask_pos d (z-y)) (many hr hl)
  rw [mul_assoc] at hm
  have hb := sum_le_sum hs
  rw [sum_const,nsmul_eq_mul,←mul_sum] at hb
  refine (hm.trans hb).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ B)
    (f:=fun v => mask d (z-(y+v))*P (y+v) y)
    (fun v _ _ => mul_nonneg (mask_pos ..) ((Axial.kernel h).pos _ _))).trans_eq ?_
  exact Equiv.sum_comp (Equiv.addLeft y) (fun x => mask d (z-x)*P x y)

open Moat.LocalTest Moat.Valve
variable {X : Type} [Fintype X] {F : Site L → X → ℂ}

theorem response_cost (h : Frame r (pieces L r)) (hr : r ≤ 1/42) (hl : 20 ≤ r*L)
    (hd : 1/(r*L) ≤ d) (ha : 0 < a) (hf : ∀ y, Moat.weight (F y) ≤ a)
    (z : Site L) (φ : Wave X) :
    (∑ y, mask d (z-y) * response
      (Valve.window (Valve.square (Axial.window (pieces L r)) y) F) ha (lower (F y) φ)) ≤
      2^32*((102*d*L)^2*(20000000^4*‖φ‖^2)) := by
  have hm := Axial.mesh h hr (by linarith)
  have hp := h.1
  have hd' := (by positivity : 0 < 1/(r*L)).trans_le hd
  have hdL : 1 ≤ d*L := (div_le_iff₀ (by exact_mod_cast NeZero.pos L : 0 < (L:ℝ))).mp
    ((one_div_le_one_div_of_le (by positivity : 0 < r*L)
      (mul_le_of_le_one_left (Nat.cast_nonneg L) (by linarith : r ≤ 1))).trans hd)
  let R := fun y => response (Valve.window (Valve.square (Axial.window (pieces L r)) y) F)
    ha (lower (F y) φ)
  refine (sum_le_sum (s:=univ) fun y _ =>
    mul_le_mul_of_nonneg_right (dominate h hl hd z y) (show 0 ≤ R y from response_nonneg ..)).trans ?_
  simp only [mul_assoc,←mul_sum,sum_mul]
  rw [sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [←mul_assoc 102]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (area hd' hdL) (by positivity :
    0 ≤ 20000000^4*‖φ‖^2))
  rw [←Equiv.sum_comp (Equiv.subLeft z) (mask d),sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (hm.nearby F ha hf x φ) (mask_pos d (z-x))

end Twill
end Moat
