module

public import Moat.Gram

/-! # Weighted normal ordering with a diagonal commutator
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cradle

variable {X I : Type} [Fintype X] [Fintype I] {H : I → X → ℂ}
    {w : I → ℝ} {r e : ℝ}

def Canon (H : I → X → ℂ) (r : ℝ) : Prop :=
  ∀ i j, overlap (H i) (H j) = if i = j then (r:ℂ) else 0

def form (H : I → X → ℂ) (f : I → Wave X) :=
  ∑ i, raise (H i) (f i)

def drift (H : I → X → ℂ) (f : I → Wave X) (i j : I) := lower (H j) (f i)

def size (f : I → Wave X) := ∑ i, ‖f i‖^2

def net (w : I → ℝ) (F : I → I → Wave X) :=
  ∑ i, ∑ j, (w i/w j)*‖F i j‖^2

def swap (F : I → I → Wave X) :=
  ∑ i, ∑ j, (⟪F i j,F j i⟫_ℂ).re

theorem expand (hH : Canon H r) (f : I → Wave X) :
    ‖form H f‖^2 = r*size f + swap (drift H f) := by
  rw [form,Dual.create]
  congr 1
  unfold size
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · rw [hH,if_pos rfl,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,inner_norm_sq]
  · intro j _ h
    rw [hH,if_neg (Ne.symm h),zero_mul,Complex.zero_re]
  · simp

theorem pull (hH : Canon H r) (f : I → Wave X) (j : I) :
    lower (H j) (form H f) = form H (fun i => lower (H j) (f i)) + (r:ℂ) • f j := by
  simp only [form,map_sum,lower_raise,sum_add_distrib]
  congr 1
  rw [sum_eq_single j]
  · rw [hH,if_pos rfl]
  · intro i _ h
    rw [hH,if_neg (Ne.symm h),zero_smul]
  · simp

omit [Fintype I] in
theorem young {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v : Wave X) :
    2*(⟪u,v⟫_ℂ).re ≤ a/b*‖u‖^2+b/a*‖v‖^2 := by
  have hh := (Complex.re_le_norm ⟪u,v⟫_ℂ).trans (norm_inner_le_norm _ _)
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  field_simp
  linarith only [sq_nonneg (a*‖u‖-b*‖v‖)]

theorem swap_le (hw : ∀ i, 0 < w i) (F : I → I → Wave X) :
    swap F ≤ net w F :=
  Dual.diagonal _ _ fun i j => young (hw i) (hw j) (F i j) (F j i)

theorem one (hH : Canon H r) (hw : ∀ i, 0 < w i) (f : I → Wave X) :
    ‖form H f‖^2 ≤ r*size f + net w (drift H f) := by
  rw [expand hH]
  exact add_le_add le_rfl (swap_le hw _)

theorem net_nonneg (hw : ∀ i, 0 < w i) (F : I → I → Wave X) :
    0 ≤ net w F :=
  sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (div_nonneg (hw i).le (hw j).le) (sq_nonneg _)

end Cradle
end Moat
