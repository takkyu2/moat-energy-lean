module

public import Moat.NettleLabels

/-! # A Fourier cost retaining the removed part and its full kinetic cross term
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Nettle
open Moat.Crush Moat.Truncated
variable {L N M : ℕ} [NeZero L] {u : Repulsion} {ψ φ : Wave (Site L)}
    {a b μ : ℝ} {j : Occ (Site L)} {x : Site L}
local notation "𝑲" => Site L
local notation "𝑿" => Wave (Site L)
local notation "𝑽" => volume L
def expense (b : ℝ) (φ : 𝑿) (D : 𝑲 → 𝑿) :=
  ∑ k, (g (momentum k))^2 * ‖mode k φ + fourier D k‖^2 + b*∑ x, ‖D x‖^2

theorem split_expense (hb : 0 ≤ b) (ψ : 𝑿) :
    ∑ j ∈ tags ψ, expense b (part j ψ) (removed j ψ) ≤ kinetic ψ + b*pairs ψ := by
  simp only [expense,split_mode,sum_add_distrib,←mul_sum,kinetic_eq]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (split_bad ψ) hb)
  rw [sum_comm]
  simp_rw [←mul_sum]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (split_le _ _) (sq_nonneg _)

theorem budget (hb : 0 ≤ b) (hμ : 0 ≤ μ) (ht : b+μ ≤ u.strength/2) (ψ : 𝑿) :
    ∑ j ∈ tags ψ, (expense b (part j ψ) (removed j ψ) +
      μ*((number j:ℝ)*‖part j ψ‖^2)) ≤ form u ψ := by
  rw [sum_add_distrib,←mul_sum,form]
  linarith only [split_expense hb ψ,mul_le_mul_of_nonneg_left (lost ψ) hμ,
    mul_le_mul_of_nonneg_right ht (pairs_nonneg ψ)]

theorem normalize (hp : 0 < ‖φ‖) (D : 𝑲 → 𝑿) (b : ℝ) :
    ‖φ‖^2 * expense b (unitVec φ) (fun x => (‖φ‖:ℂ)⁻¹ • D x) = expense b φ D := by
  have he (k : 𝑲) : fourier (fun x => (‖φ‖:ℂ)⁻¹ • D x) k =
      (‖φ‖:ℂ)⁻¹ • fourier D k := by
    simp only [fourier,smul_sum,smul_comm (‖φ‖:ℂ)⁻¹]
  simp only [expense,unitVec,he,map_smul,←smul_add,norm_smul,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,mul_pow,inv_pow,
    mul_add,mul_sum]
  exact congrArg₂ (· + ·) (sum_congr rfl fun _ _ => by field_simp)
    (sum_congr rfl fun _ _ => by field_simp)

theorem coarse (ha : 0 < a) (hb : a⁻¹ ≤ b) (φ : 𝑿) (D : 𝑲 → 𝑿) :
    cost a φ ≤ expense b φ D := by
  have he := sum_le_sum (s:=univ) fun k _ => scalar ha (g (momentum k))
    (mode k φ + fourier D k) (fourier D k)
  simp only [add_sub_cancel_right,sum_add_distrib,←mul_sum,parseval] at he
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hb
    (sum_nonneg fun _ _ => sq_nonneg _)))

end Nettle
end Moat
