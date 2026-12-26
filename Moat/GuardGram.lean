module

public import Moat.RecordCapture

/-! # A Gram matrix estimate for arbitrary lists of local modes
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Guard
open Moat.Dual Moat.LocalTest Moat.Record
variable {X I : Type} [Fintype X] [Fintype I] {f z : X → ℂ} {G : I → X → ℂ} {a b : ℝ}


/-- The commutator term in the square of the occupation is positive even
when the row sums of the commutator matrix are large. -/
theorem gram_positive (G : I → X → ℂ) (v : I → Wave X) :
    0 ≤ ∑ i, ∑ j, (overlap (G i) (G j) * ⟪v i,v j⟫_ℂ).re := by
  have he : (∑ x, ‖∑ i, conj (G i x) • v i‖^2) =
      ∑ i, ∑ j, (overlap (G i) (G j) * ⟪v i,v j⟫_ℂ).re := by
    simp only [←inner_norm_sq,sum_inner]
    simp only [inner_sum,inner_smul_left,inner_smul_right,starRingEnd_self_apply,
      overlap,sum_mul,mul_assoc,mul_left_comm (conj _),Complex.re_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [←he]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem pairs_le (G : I → X → ℂ) (φ : Wave X) :
    (∑ i, ∑ j, ‖lower (G j) (lower (G i) φ)‖^2) ≤ ‖occ G φ‖^2 := by
  rw [occ_apply,create]
  refine le_add_of_nonneg_of_le (gram_positive ..) ?_
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
    rw [lower_comm (G i),inner_norm_sq]

theorem pair_budget (G : I → X → ℂ) (ha : 0 < a) (φ : Wave X) :
    (∑ i, ∑ j, ‖lower (G j) (lower (G i) φ)‖^2) + a*localMass G φ ≤
      ‖denominator G a φ‖^2 := by
  rw [denom_square]
  linarith only [pairs_le G φ,mul_nonneg ha.le (mass_nonneg G φ),mul_nonneg (sq_nonneg a)
    (sq_nonneg ‖φ‖)]

def modes (f : X → ℂ) (G : I → X → ℂ) : Option I → X → ℂ
  | none => f
  | some i => G i

theorem modes_mass (f : X → ℂ) (G : I → X → ℂ) (φ : Wave X) :
    localMass (modes f G) φ = ‖lower f φ‖^2 + localMass G φ := by
  simp only [localMass,Fintype.sum_option,modes]

theorem lifted (hf : weight f ≤ a) (ha : 0 < a) (G : I → X → ℂ) (φ : Wave X) :
    ∑ i, ‖raise f (lower (G i) φ)‖^2 ≤ ‖denominator (modes f G) a φ‖^2 := by
  refine le_trans ?_ (pair_budget _ ha _)
  rw [modes_mass,Fintype.sum_option]
  simp only [modes,raise_norm_sq,sum_add_distrib,←mul_sum]
  refine add_le_add ?_ (mul_le_mul hf (le_add_of_nonneg_left (sq_nonneg _)) (mass_nonneg G _) ha.le)
  refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => sq_nonneg _) (sum_le_sum ?_)
  intro i _
  rw [Fintype.sum_option]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

end Guard
end Moat
