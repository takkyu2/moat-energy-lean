module

public import Moat.TrioPhase

/-! # Summing the local Parseval estimates after restoring a radial multiplier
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


def piece (Z : Finset (Site L)) (U : Site L → I → ℝ) (T : Site L → I → E →ₗ[ℂ] F)
    (v : Site L → E) (z t : Site L) := ∑ a, ‖group Z U T (twist v z) t a‖^2

theorem piece_total (hu : ∀ P, ∑ i, U P i ^ 2 ≤ A) (ha : 0 ≤ A)
    (ht : ∀ y w, ∑ i, ‖T y i w‖^2 ≤ M*‖w‖^2) (Z : Finset (Site L))
    (v : Site L → E) (z : Site L) :
    ∑ t, piece Z U T v z t ≤ volume L * (A * (M * ((Z.card:ℝ)*∑ q, ‖v q‖^2))) := by
  simpa only [piece,twist,norm_smul,phase_norm,one_mul] using total hu ha ht Z (twist v z)

theorem centered_le (hz : 0 < (Z.card:ℝ)) (hc : expands ρ c) (t : Site L)
    (hd : degree (links Z U ρ v t) D) (T : Site L → I → E →ₗ[ℂ] F) :
    (Z.card:ℝ)^2 * centered (smooth Z U) T ρ v t ≤
      ∑ z, ‖c z‖ * (D/2 * (piece Z U T v z t + piece Z U T v (-z) t)) := by
  rw [localize hz]
  simp_rw [restrict hc]
  conv => lhs;arg 2;ext a;rw [sum_comm]
  rw [sum_comm]
  apply sum_le_sum
  intro z _
  refine (edges hd (flip Z U ρ v t) (group Z U T (twist v z) t)
    (group Z U T (twist v (-z)) t) (c z * phase z t)).trans_eq ?_
  rw [norm_mul,phase_norm,mul_one]
  rfl

theorem restore (hz : 0 < (Z.card:ℝ)) (hc : expands ρ c)
    (hu : ∀ P, ∑ i, U P i ^ 2 ≤ A) (ha : 0 ≤ A)
    (ht : ∀ y w, ∑ i, ‖T y i w‖^2 ≤ M*‖w‖^2)
    (hd : ∀ t, degree (links Z U ρ v t) D) (hd' : 0 ≤ D) :
    ∑ t, centered (smooth Z U) T ρ v t ≤
      volume L * ((∑ z, ‖c z‖) * (D/Z.card) * A * M * ∑ q, ‖v q‖^2) := by
  apply le_of_mul_le_mul_left _ (pow_pos hz 2)
  rw [mul_sum]
  refine (sum_le_sum (fun t _ => centered_le hz hc t (hd t) T)).trans ?_
  rw [sum_comm]
  simp only [←mul_sum,sum_add_distrib]
  refine (sum_le_sum (s:=univ) fun z _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
      (piece_total hu ha ht Z v z) (piece_total hu ha ht Z v (-z))) (div_nonneg hd' (by norm_num : (0:ℝ) ≤ 2)))
      (norm_nonneg (c z))).trans_eq ?_
  rw [←sum_mul]
  field_simp
  ring

end Trio
end Moat
