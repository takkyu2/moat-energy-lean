module

public import Moat.TwillCircle

/-! # The spatial weight and its area budget in two dimensions
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Twill

open Moat.Chords Moat.Side
variable {L : ℕ} [NeZero L] {x y z k p q : Site L} {a b t d u r : ℝ}

def factor (d : ℝ) (k x : Site L) := key (1/d) (phase k x)

def handle (d : ℝ) (x : Site L) := factor d (ex L) x * factor d (ey L) x

def weight (d : ℝ) (x : Site L) := ‖handle d x‖^2

def mask (d : ℝ) (x : Site L) := (weight d x)⁻¹

theorem factor_min (hd : 0 < d) (k x : Site L) : 1 ≤ ‖factor d k x‖ :=
  key_min (by positivity) (phase_norm k x)

theorem handle_min (hd : 0 < d) (x : Site L) : 1 ≤ ‖handle d x‖ := by
  rw [handle,norm_mul]
  exact one_le_mul_of_one_le_of_one_le (factor_min hd ..) (factor_min hd ..)

theorem weight_min (hd : 0 < d) (x : Site L) : 1 ≤ weight d x :=
  one_le_pow₀ (handle_min hd x)

theorem mask_pos (d : ℝ) (x : Site L) : 0 ≤ mask d x := inv_nonneg.mpr (sq_nonneg _)

theorem mask_le (hd : 0 < d) (x : Site L) : mask d x ≤ 1 :=
  inv_le_one_of_one_le₀ (weight_min hd x)

theorem split_mask (d : ℝ) (x y : ZMod L) :
    mask d (x,y) = cost d x * cost d y := by
  simp only [mask,weight,handle,norm_mul,mul_pow,mul_inv,factor,ex,ey,phase,one_mul,
    zero_mul,zero_add,add_zero,cost]

theorem area (hd : 0 < d) (hl : 1 ≤ d*L) :
    (∑ x : Site L, mask d x) ≤ (102*d*L)^2 := by
  rw [Fintype.sum_prod_type]
  simp only [split_mask,←mul_sum,←sum_mul,←sq]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => inv_nonneg.mpr (sq_nonneg _)) (circle hd hl) _

theorem centered (hd : 0 < d) (hl : 1 ≤ d*L) (z : Site L) :
    (∑ x : Site L, mask d (z-x)) ≤ (102*d*L)^2 :=
  ((Equiv.subLeft z).sum_comp (mask d)).trans_le (area hd hl)

end Twill
end Moat
