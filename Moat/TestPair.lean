module

public import Moat.Resolvent

/-! # Contractive tests with overlapping modes, without a joint occupation basis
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

theorem schur (h : RowBound f d) (v : I → Wave X) :
    ∑ i, ∑ j, ‖overlap (f i) (f j)‖ * ‖v i‖ * ‖v j‖ ≤ d * ∑ i, ‖v i‖^2 := by
  refine le_trans (diagonal _ (fun i j => ‖overlap (f i) (f j)‖ * ‖v i‖^2) ?_) ?_
  · intro i j
    rw [Dual.swap (f j) (f i)]
    linarith only [mul_nonneg (norm_nonneg (overlap (f i) (f j)))
      (sq_nonneg (‖v i‖-‖v j‖))]
  · rw [mul_sum]
    exact sum_le_sum fun i _ => by
      rw [←sum_mul]
      exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

theorem gram_lower (h : RowBound f d) (v : I → Wave X) :
    -(d * ∑ i, ‖v i‖^2) ≤
      ∑ i, ∑ j, (overlap (f i) (f j) * ⟪v i,v j⟫_ℂ).re := by
  refine (neg_le_neg (schur h v)).trans ?_
  simp only [←sum_neg_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => neg_le.mp ?_
  refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ?_)
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)

def two (f : I → X → ℂ) (φ : Wave X) (i j : I) := lower (f j) (lower (f i) φ)

omit [Fintype I] in
theorem commute (f : I → X → ℂ) (φ : Wave X) (i j : I) :
    two f φ i j = two f φ j i := lower_comm _ _ _

theorem square_cost (h : RowBound f d) (φ : Wave X) :
    ∑ i, ∑ j, ‖two f φ i j‖^2 ≤ ‖occ f φ‖^2 + d*localMass f φ := by
  rw [occ_apply,create]
  have h₁ := gram_lower h (fun i => lower (f i) φ)
  have he (i j : I) : (⟪lower (f j) (lower (f i) φ),lower (f i) (lower (f j) φ)⟫_ℂ).re =
      ‖two f φ i j‖^2 := by rw [lower_comm (f i),inner_norm_sq];rfl
  simp only [he,localMass]
  linarith only [h₁]

theorem charge (h : RowBound f d) (_hd : 0 < d) (φ : Wave X) :
    (∑ i, ∑ j, ‖two f φ i j‖^2) + d*localMass f φ ≤ ‖denominator f d φ‖^2 := by
  rw [denom_square]
  linarith only [square_cost h φ,mul_nonneg (sq_nonneg d) (sq_nonneg ‖φ‖)]

theorem contract (h : RowBound f d) (hd : 0 < d) (φ : Wave X) :
    (∑ i, ∑ j, ‖two f φ i j‖^2) ≤ ‖denominator f d φ‖^2 :=
  (le_add_of_nonneg_right (mul_nonneg hd.le (mass_nonneg f φ))).trans (charge h hd φ)

def test (f : I → X → ℂ) (hd : 0 < d) (i j : I) : Module.End ℂ (Wave X) :=
  lower (f j) ∘ₗ (lower (f i)) ∘ₗ resolve f hd

theorem test_apply (hd : 0 < d) (i j : I) (ψ : Wave X) :
    test f hd i j ψ = two f (resolve f hd ψ) i j := rfl

theorem test_bound (h : RowBound f d) (hd : 0 < d) (ψ : Wave X) :
    ∑ i, ∑ j, ‖test f hd i j ψ‖^2 ≤ ‖ψ‖^2 := by
  simpa only [test_apply,solution] using contract h hd (resolve f hd ψ)

theorem test_comm (hd : 0 < d) {g : X → ℂ} (h : ∀ i, overlap g (f i) = 0)
    (i j : I) (ψ : Wave X) :
    lower g (test f hd i j ψ) = test f hd i j (lower g ψ) := by
  simp only [test_apply,two,lower_comm g,resolve_comm f _ hd h]

end LocalTest
end Moat
