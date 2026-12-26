module

public import Moat.Trio

/-! # Local Parseval applied to a single displacement of the high normal term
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


theorem array (h : ∀ y w, ∑ i, ‖T y i w‖^2 ≤ M*‖w‖^2) (v : Site L → E) :
    ∑ t, ∑ i, ‖fourier (fun y => T y i (synthesize v y)) t‖^2 ≤ M*∑ q, ‖v q‖^2 := by
  rw [sum_comm]
  simp_rw [parseval]
  rw [sum_comm]
  refine (sum_le_sum (fun y _ => h y (synthesize v y))).trans_eq ?_
  rw [←mul_sum,←parseval]
  simp_rw [inversion]

omit [NeZero L] in
theorem one (hu : ∀ P, ∑ i, U P i ^ 2 ≤ A) (P : Site L) (v : I → F) :
    ‖∑ i, (U P i:ℂ) • v i‖^2 ≤ A*∑ i, ‖v i‖^2 := by
  have hh : span (row U) A := fun p => by simpa only [row,Fintype.sum_unique] using hu p
  simpa only [row,Fintype.sum_unique] using hh.bound P v

theorem fixed (hu : ∀ P, ∑ i, U P i ^ 2 ≤ A) (ha : 0 ≤ A)
    (ht : ∀ y w, ∑ i, ‖T y i w‖^2 ≤ M*‖w‖^2) (Z : Finset (Site L)) (a : Site L)
    (v : Site L → E) :
    ∑ t, ‖group Z U T v t a‖^2 ≤ volume L * (A * (M * ∑ q, ‖Lens.strip Z a v q‖^2)) := by
  simp_rw [gather,norm_smul,Complex.norm_natCast,mul_pow,← mul_sum]
  refine mul_le_mul_of_nonneg_left (le_trans ?_
    (mul_le_mul_of_nonneg_left (array ht (Lens.strip Z a v)) ha)) (by positivity)
  rw [mul_sum]
  exact sum_le_sum fun t _ => one hu (t+a) _

omit [InnerProductSpace ℂ E] in
theorem count (Z : Finset (Site L)) (v : Site L → E) :
    ∑ a, ∑ q, ‖Lens.strip Z a v q‖^2 = (Z.card:ℝ) * ∑ q, ‖v q‖^2 := by
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro q _
  have he := reindex Z (fun _ => ‖v q‖^2) 0 q
  rw [sum_const,nsmul_eq_mul] at he
  rw [he]
  exact sum_congr rfl fun a _ => by by_cases hm : a+q ∈ Z <;> simp [Lens.strip,hm]

theorem total (hu : ∀ P, ∑ i, U P i ^ 2 ≤ A) (ha : 0 ≤ A)
    (ht : ∀ y w, ∑ i, ‖T y i w‖^2 ≤ M*‖w‖^2) (Z : Finset (Site L))
    (v : Site L → E) :
    ∑ t, ∑ a, ‖group Z U T v t a‖^2 ≤
      volume L * (A * (M * ((Z.card:ℝ)*∑ q, ‖v q‖^2))) := by
  rw [sum_comm]
  refine (sum_le_sum (fun a _ => fixed hu ha ht Z a v)).trans_eq ?_
  rw [←mul_sum,←mul_sum,←mul_sum,count]

end Trio
end Moat
