module

public import Moat.Support

/-! # A positive two-mode weight and the cost of commuting the resolvent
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

def W (f : I → X → ℂ) (d : ℝ) (φ : Wave X) (i j : I) :=
  localMass f (two f φ i j) + d*‖two f φ i j‖^2

def cross (f : I → X → ℂ) (φ : Wave X) (i j : I) :=
  (⟪two f φ i j,mix f (two f φ i) j⟫_ℂ).re

theorem cross_abs (h : RowBound f d) (φ : Wave X) (i : I) :
    ∑ j, |cross f φ i j| ≤ d * ∑ j, ‖two f φ i j‖^2 := by
  refine le_trans ?_ (schur h (two f φ i))
  refine sum_le_sum fun j _ => ?_
  rw [cross,mix,inner_sum,Complex.re_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k _ => ?_)
  rw [inner_smul_right]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)

theorem two_denom (f : I → X → ℂ) (d : ℝ) (φ : Wave X) (i j : I) :
    two f (denominator f d φ) i j = denominator f d (two f φ i j) +
      mix f (two f φ i) j + mix f (two f φ j) i := by
  simp only [two,lower_denom,map_add,map_sum,map_smul,mix]
  congr 1
  exact sum_congr rfl fun k _ => by rw [lower_comm (f j) (f k)]

theorem W_nonneg (f : I → X → ℂ) (hd : 0 < d) (φ : Wave X) (i j : I) :
    0 ≤ W f d φ i j := add_nonneg (mass_nonneg _ _) (mul_nonneg hd.le (sq_nonneg _))

theorem E_eq (f : I → X → ℂ) (d : ℝ) (φ : Wave X) (i j : I) :
    E f d φ i j = W f d φ i j + cross f φ i j + cross f φ j i := by
  rw [E,two_denom,inner_add_right,inner_add_right,Complex.add_re,Complex.add_re,denom_re,W,
    add_comm (d*_)]
  congr 1
  rw [cross,commute _ _ j i]

theorem E_abs (h : RowBound f d) (hd : 0 < d) (φ : Wave X) :
    ∑ i, ∑ j, |E f d φ i j - W f d φ i j| ≤ 2*d*‖denominator f d φ‖^2 := by
  have ha : ∑ i, ∑ j, |cross f φ i j| ≤ d * ‖denominator f d φ‖^2 := by
    refine (sum_le_sum fun i _ => cross_abs h φ i).trans ?_
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (contract h hd φ) hd.le
  calc
    _ ≤ ∑ i, ∑ j, (|cross f φ i j| + |cross f φ j i|) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rw [E_eq,add_assoc,add_sub_cancel_left]
      exact abs_add_le _ _
    _ ≤ _ := by
      simp only [sum_add_distrib]
      rw [show (∑ i, ∑ j, |cross f φ j i|) = ∑ i, ∑ j, |cross f φ i j| by rw [sum_comm]]
      linarith only [ha]

def H (f : I → X → ℂ) (d : ℝ) (φ : Wave X) (i : I) :=
  (∑ k, ‖two f φ i k‖^2) + d*‖lower (f i) φ‖^2

theorem H_total (h : RowBound f d) (hd : 0 < d) (φ : Wave X) :
    ∑ i, H f d φ i ≤ ‖denominator f d φ‖^2 := by
  simpa only [H,sum_add_distrib,←mul_sum,localMass] using charge h hd φ

theorem H_nonneg (f : I → X → ℂ) (hd : 0 < d) (φ : Wave X) (i : I) :
    0 ≤ H f d φ i := add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg hd.le (sq_nonneg _))

theorem HW (f : I → X → ℂ) (d : ℝ) (φ : Wave X) (i j : I) :
    W f d φ i j = (∑ k, ‖two f (lower (f k) φ) i j‖^2) + d*‖two f φ i j‖^2 := by
  unfold W localMass
  refine congrArg (· + _) (sum_congr rfl fun k _ => ?_)
  rw [two,lower_comm (f k) (f j),lower_comm (f k) (f i)];rfl

end LocalTest
end Moat
