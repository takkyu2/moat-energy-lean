module

public import Moat.PositivePair

/-! # Bounding all neighboring and opposite-window contributions by the diagonals
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace LocalTest
open Moat.Dual

variable {X I : Type} [Fintype X] [Fintype I]
variable {f : I → X → ℂ} {d : ℝ}

theorem overlap_le (h : RowBound f d) (i j : I) : ‖overlap (f i) (f j)‖ ≤ d :=
  (single_le_sum (f := fun k => ‖overlap (f i) (f k)‖)
    (fun _ _ => norm_nonneg _) (mem_univ j)).trans (h i)

theorem weight_le (h : RowBound f d) (i : I) : weight (f i) ≤ d := by
  simpa only [overlap_self,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg _)]
    using overlap_le h i i

omit [Fintype I] in
theorem two_inner (f : I → X → ℂ) (φ : Wave X) (i j : I) :
    (⟪raise (f i) (lower (f i) φ),raise (f j) (lower (f j) φ)⟫_ℂ).re =
    ‖two f φ i j‖^2 + (overlap (f i) (f j) * ⟪lower (f i) φ,lower (f j) φ⟫_ℂ).re := by
  rw [raise_adj,lower_raise,inner_add_right,←lower_adj,inner_smul_right,Complex.add_re,
    lower_comm (f i) (f j),inner_norm_sq]
  rfl

theorem near_pair (h : RowBound f d) (hd : 0 < d) (φ : Wave X) (i j : I) :
    2*‖two f φ i j‖^2 ≤ ‖two f φ i i‖^2 + ‖two f φ j j‖^2 +
      2*d*(‖lower (f i) φ‖^2 + ‖lower (f j) φ‖^2) := by
  have hs (a b : Wave X) : 2*(⟪a,b⟫_ℂ).re ≤ ‖a‖^2 + ‖b‖^2 := by
    linarith only [sq_nonneg (‖a‖-‖b‖),(Complex.re_le_norm ⟪a,b⟫_ℂ).trans (norm_inner_le_norm _ _)]
  have he := hs (raise (f i) (lower (f i) φ)) (raise (f j) (lower (f j) φ))
  rw [two_inner,raise_norm_sq,raise_norm_sq] at he
  have hh : -(overlap (f i) (f j) * ⟪lower (f i) φ,lower (f j) φ⟫_ℂ).re ≤
      d*(‖lower (f i) φ‖*‖lower (f j) φ‖) := by
    refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ?_)
    rw [norm_mul]
    exact mul_le_mul (overlap_le h i j) (norm_inner_le_norm _ _) (norm_nonneg _) hd.le
  unfold two at *
  linarith only [he,hh,mul_le_mul_of_nonneg_right (weight_le h i) (sq_nonneg ‖lower (f i) φ‖),
    mul_le_mul_of_nonneg_right (weight_le h j) (sq_nonneg ‖lower (f j) φ‖),
    mul_nonneg hd.le (sq_nonneg (‖lower (f i) φ‖ - ‖lower (f j) φ‖))]

theorem near_W (h : RowBound f d) (hd : 0 < d) (φ : Wave X) (i j : I) :
    2*W f d φ i j ≤ W f d φ i i + W f d φ j j + 2*d*(H f d φ i + H f d φ j) := by
  have hs := sum_le_sum (s := univ) (fun k _ => near_pair h hd (lower (f k) φ) i j)
  have ha (x k : I) : lower (f x) (lower (f k) φ) = two f φ x k := lower_comm _ _ _
  simp only [sum_add_distrib,←mul_sum,ha] at hs
  rw [HW,HW _ _ _ i i,HW _ _ _ j j,H,H]
  linarith only [hs,mul_le_mul_of_nonneg_left (near_pair h hd φ i j) hd.le]

/-- The degree-weighted diagonal. Its error has small total mass. -/
def diag (f : I → X → ℂ) (d : ℝ) (φ : Wave X) (i : I) :=
  W f d φ i i + 2*d*H f d φ i

theorem diag_pos (f : I → X → ℂ) (hd : 0 < d) (φ : Wave X) (i : I) :
    0 ≤ diag f d φ i :=
  add_nonneg (W_nonneg f hd φ i i) (mul_nonneg (by positivity) (H_nonneg f hd φ i))

theorem near_diag (h : RowBound f d) (hd : 0 < d) (φ : Wave X) (i j : I) :
    W f d φ i j ≤ diag f d φ i + diag f d φ j := by
  unfold diag
  linarith only [near_W h hd φ i j,W_nonneg f hd φ i j]

end LocalTest
end Moat
