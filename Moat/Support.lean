module

public import Moat.TestPair

/-! # Capture the mass of any designated family of local modes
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

def mix (f : I → X → ℂ) (v : I → Wave X) (i : I) :=
  ∑ j, overlap (f i) (f j) • v j

theorem mix_point (h : RowBound f d) (v : I → Wave X) (i : I) :
    ‖mix f v i‖^2 ≤ d * ∑ j, ‖overlap (f i) (f j)‖ * ‖v j‖^2 := by
  let A j := ‖overlap (f i) (f j)‖
  have ha (j : I) : 0 ≤ A j := norm_nonneg _
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans ?_
  simp only [norm_smul]
  have he := sum_mul_sq_le_sq_mul_sq univ (fun j => √(A j)) (fun j => √(A j)*‖v j‖)
  simp only [←mul_assoc,mul_self_sqrt (ha _),mul_pow,sq_sqrt (ha _)] at he
  exact he.trans (mul_le_mul_of_nonneg_right (h i)
    (sum_nonneg fun _ _ => mul_nonneg (ha _) (sq_nonneg _)))

theorem mix_bound (h : RowBound f d) (hd : 0 < d) (v : I → Wave X) :
    ∑ i, ‖mix f v i‖^2 ≤ d^2 * ∑ i, ‖v i‖^2 := by
  refine (sum_le_sum fun i _ => mix_point h v i).trans ?_
  rw [←mul_sum,sum_comm,sq,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hd.le
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  simp_rw [Dual.swap _ (f j),←sum_mul]
  exact mul_le_mul_of_nonneg_right (h j) (sq_nonneg _)

def E (f : I → X → ℂ) (d : ℝ) (φ : Wave X) (i j : I) :=
  (⟪two f φ i j,two f (denominator f d φ) i j⟫_ℂ).re

def debit (f : I → X → ℂ) (d : ℝ) (φ : Wave X) (i : I) :=
  2 * (d^2*‖lower (f i) φ‖^2 + ‖mix f (fun j => lower (f j) φ) i‖^2)

theorem debit_nonneg (f : I → X → ℂ) (d : ℝ) (φ : Wave X) (i : I) :
    0 ≤ debit f d φ i := by unfold debit;positivity

theorem debit_bound (h : RowBound f d) (hd : 0 < d) (φ : Wave X) :
    ∑ i, debit f d φ i ≤ 4*d*‖denominator f d φ‖^2 := by
  simp only [debit,←mul_sum,sum_add_distrib]
  have he := mul_le_mul_of_nonneg_left (mass_charge f φ hd) hd.le
  unfold localMass at he
  linarith only [mix_bound h hd (fun i => lower (f i) φ),he]

omit [Fintype X] in
theorem surcharge (φ ψ χ : Wave X) (d : ℝ) :
    2*(⟪(d:ℂ) • φ + χ,ψ⟫_ℂ).re ≤ ‖ψ‖^2 + 2*(d^2*‖φ‖^2+‖χ‖^2) := by
  have hs := ((Complex.re_le_norm ⟪(d:ℂ) • φ + χ,ψ⟫_ℂ).trans
    (norm_inner_le_norm _ _)).trans (mul_le_mul_of_nonneg_right
    (norm_add_le _ _) (norm_nonneg _))
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs] at hs
  have he : (|d| * ‖φ‖)^2 = d^2*‖φ‖^2 := by rw [mul_pow,sq_abs]
  linarith only [hs,he,sq_nonneg (‖ψ‖-(|d| * ‖φ‖+‖χ‖)),sq_nonneg (|d| * ‖φ‖-‖χ‖)]

theorem recover (f : I → X → ℂ) (d : ℝ) (φ : Wave X) (i : I) :
    ‖lower (f i) (denominator f d φ)‖^2 ≤ 2*(∑ j, E f d φ i j) + debit f d φ i := by
  let v := lower (f i) (denominator f d φ)
  let w := lower (f i) φ
  let z := mix f (fun j => lower (f j) φ) i
  have hv : v = (d:ℂ) • w + z + occ f w := by
    dsimp only [v,w,z,mix]
    rw [lower_denom,denom_apply,add_right_comm]
  have hh : ‖v‖^2 = (⟪(d:ℂ) • w + z,v⟫_ℂ).re + ∑ j, E f d φ i j := by
    rw [← inner_norm_sq]
    conv => lhs;arg 1;lhs;rw [hv]
    rw [inner_add_left,Complex.add_re,occ_left,Complex.re_sum]
    rfl
  change ‖v‖^2 ≤ _ + 2*(d^2*‖w‖^2+‖z‖^2)
  linarith only [hh,surcharge w v z d]

end LocalTest
end Moat
