module

public import Moat.TrioCost

/-! # From a crossed normal product to a bound by the degree of each shell
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Trio
open Moat.Lens
variable {L : ℕ} [NeZero L] {I : Type} [Fintype I]
    {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {U : Site L → I → ℝ} {T : Site L → I → E →ₗ[ℂ] F}
    {Z : Finset (Site L)} {v : Site L → E} {ρ : Site L → ℝ} {A M D : ℝ}

variable {c : Site L → ℂ}


def crossed (U : Site L → I → ℝ) (T : Site L → I → E →ₗ[ℂ] F)
    (ρ : Site L → ℝ) (v : Site L → E) :=
  ∑ k, ρ k * ∑ q, ∑ p, (⟪field U T (k+q) (v p),field U T (k+p) (v q)⟫_ℂ).re

theorem reindex (U : Site L → I → ℝ) (T : Site L → I → E →ₗ[ℂ] F)
    (ρ : Site L → ℝ) (v : Site L → E) :
    crossed U T ρ v = ∑ t, centered U T ρ v t := by
  simp only [crossed,centered,mul_sum]
  conv => lhs;arg 2;ext k;rw [sum_comm]
  rw [sum_comm]
  conv => rhs;rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  conv => rhs;rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  refine Fintype.sum_equiv (Equiv.addRight (p+q)) _ _ fun k => ?_
  simp only [Equiv.coe_addRight]
  rw [show k+(p+q)-p=k+q by abel,add_sub_cancel_right,
    show k+(p+q)-q=k+p by abel]

theorem bound (hz : 0 < (Z.card:ℝ)) (hc : expands ρ c)
    (hu : ∀ P, ∑ i, U P i ^ 2 ≤ A) (ha : 0 ≤ A)
    (ht : ∀ y w, ∑ i, ‖T y i w‖^2 ≤ M*‖w‖^2)
    (hd : ∀ t, degree (links Z U ρ v t) D) (hd' : 0 ≤ D) :
    crossed (smooth Z U) T ρ v / volume L ≤
      (∑ z, ‖c z‖) * (D/Z.card) * A * M * ∑ q, ‖v q‖^2 := by
  rw [reindex,div_le_iff₀' (volume_pos L)]
  exact restore hz hc hu ha ht hd hd'

end Trio
end Moat
