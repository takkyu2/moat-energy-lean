module

public import Moat.Colors

/-! # A vector-valued creation estimate with the full normal-ordering term
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Dual

variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]

def RowBound (g : I → X → ℂ) (a : ℝ) : Prop :=
  ∀ i, ∑ j, ‖overlap (g i) (g j)‖ ≤ a

theorem swap (f g : X → ℂ) : ‖overlap f g‖ = ‖overlap g f‖ := by
  have h : overlap f g = conj (overlap g f) := by simp [overlap,map_sum,mul_comm]
  rw [h,Complex.norm_conj]

theorem diagonal (M : I → I → ℝ) (N : I → I → ℝ)
    (h : ∀ i j, 2*M i j ≤ N i j + N j i) :
    ∑ i, ∑ j, M i j ≤ ∑ i, ∑ j, N i j := by
  have he := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => h i j
  simp only [←mul_sum,sum_add_distrib] at he
  have hs : (∑ i, ∑ j, N j i) = ∑ i, ∑ j, N i j := sum_comm
  rw [hs] at he
  linarith

theorem gram {g : I → X → ℂ} {a : ℝ} (h : RowBound g a) (v : I → Wave X) :
    ∑ i, ∑ j, (overlap (g i) (g j) * ⟪v i, v j⟫_ℂ).re ≤ a * ∑ i, ‖v i‖^2 := by
  refine le_trans (diagonal _ (fun i j => ‖overlap (g i) (g j)‖ * ‖v i‖^2) ?_) ?_
  · intro i j
    rw [swap (g j) (g i)]
    have hs := Complex.re_le_norm (overlap (g i) (g j) * ⟪v i, v j⟫_ℂ)
    rw [norm_mul] at hs
    have he := hs.trans (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _))
    linarith only [he,mul_nonneg (norm_nonneg (overlap (g i) (g j)))
      (sq_nonneg (‖v i‖-‖v j‖))]
  · rw [mul_sum]
    exact sum_le_sum fun i _ => by
      rw [←sum_mul]
      exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

theorem normal (g : I → X → ℂ) (v : I → Wave X) :
    ∑ i, ∑ j, (⟪lower (g j) (v i),lower (g i) (v j)⟫_ℂ).re ≤
    ∑ i, ∑ j, ‖lower (g j) (v i)‖^2 := by
  apply diagonal _ (fun i j => ‖lower (g j) (v i)‖^2)
  intro i j
  have he := (Complex.re_le_norm ⟪lower (g j) (v i),lower (g i) (v j)⟫_ℂ).trans
    (norm_inner_le_norm _ _)
  linarith only [he,sq_nonneg (‖lower (g j) (v i)‖-‖lower (g i) (v j)‖)]

theorem create (g : I → X → ℂ) (v : I → Wave X) :
    ‖∑ i, raise (g i) (v i)‖^2 =
      (∑ i, ∑ j, (overlap (g i) (g j) * ⟪v i, v j⟫_ℂ).re) +
       ∑ i, ∑ j, (⟪lower (g j) (v i),lower (g i) (v j)⟫_ℂ).re := by
  rw [←inner_norm_sq,sum_inner]
  simp only [inner_sum,raise_adj,lower_raise,inner_add_right,inner_smul_right]
  simp only [←lower_adj,Complex.re_sum,Complex.add_re,sum_add_distrib]
  rw [add_comm]

theorem create_le {g : I → X → ℂ} {a : ℝ} (h : RowBound g a) (v : I → Wave X) :
    ‖∑ i, raise (g i) (v i)‖^2 ≤ a * (∑ i, ‖v i‖^2) + ∑ i, ∑ j, ‖lower (g j) (v i)‖^2 := by
  rw [create]
  exact add_le_add (gram h v) (normal g v)

theorem row_color {g : I → X → ℂ} {a : ℝ} (h : RowBound g a)
    {K : Type} [Fintype K] (k : K) :
    RowBound (fun i => Color.paint (Color.flat K) k (g i)) ((Fintype.card K:ℝ)*a) := by
  intro i
  simp only [Color.flat_same,norm_mul,Complex.norm_natCast,←mul_sum]
  exact mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg _)

theorem re_sum_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a b : I → E) :
    (∑ i, (⟪a i,b i⟫_ℂ).re)^2 ≤ (∑ i, ‖a i‖^2) * ∑ i, ‖b i‖^2 := by
  refine le_trans ?_ (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖a i‖) (fun i => ‖b i‖))
  rw [←sq_abs (∑ _, _)]
  refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs ..).trans ?_) 2
  exact sum_le_sum fun _ _ => (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

theorem re_array_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a b : I → J → E) :
    (∑ i, ∑ j, (⟪a i j,b i j⟫_ℂ).re)^2 ≤
    (∑ i, ∑ j, ‖a i j‖^2) * ∑ i, ∑ j, ‖b i j‖^2 := by
  simpa only [Fintype.sum_prod_type] using re_sum_bound
    (fun p : I × J => a p.1 p.2) (fun p : I × J => b p.1 p.2)

end Dual
end Moat
