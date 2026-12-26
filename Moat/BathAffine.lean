module

public import Moat.BathPrice

/-! # An affine variational inequality on unrestricted Fock space
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bath
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
    {L N M : ℕ} [NeZero L] {u : Repulsion} {n μ U : ℝ}
    {ψ φ : Wave (Site L)}


def offset (u : Repulsion) (L : ℕ) (n μ : ℝ) :=
  floorCost u L n - μ * target L n

def Supports (u : Repulsion) (L : ℕ) [NeZero L] (n μ : ℝ) : Prop :=
  0 ≤ μ ∧ ∀ ψ : Wave (Site L), Fits u ψ →
    offset u L n μ*‖ψ‖^2 + μ * mass ψ ≤ form u ψ + 100 * mass ψ / L

theorem supports (u : Repulsion) (L : ℕ) [NeZero L] (hn : 0 < n) (hn' : n < 1) :
    Supports u L n (sInf (prices u L n)) := by
  let μ := sInf (prices u L n)
  refine ⟨le_csInf (exists_price _ _ hn') (lower_price hn hn'),?_⟩
  intro ψ hψ
  have hh (r) (hr : r ∈ spectrum ψ) :
      offset u L n μ*‖slice r ψ‖^2 + μ*(‖slice r ψ‖^2*r) ≤
        form u (slice r ψ) + 100*(‖slice r ψ‖^2*r)/L := by
    have he := mul_le_mul_of_nonneg_left (support hn hn' (state_slice hψ ⟨r,hr⟩))
      (sq_nonneg ‖slice r ψ‖)
    dsimp only [chargeCost] at he
    rw [mul_add,mul_add,unitVec_form (slice_pos hr)] at he
    unfold offset μ
    simp only [div_eq_mul_inv] at he ⊢
    linarith only [he]
  have ht := sum_le_sum hh
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←sum_div,←mul_sum,
    slices_form,slices_mass,slices_unit] at ht
  exact ht

end Bath
end Moat
