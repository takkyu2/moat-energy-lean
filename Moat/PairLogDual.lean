module

public import Moat.PairLogTruncated

/-! # The kinetic Cauchy estimate in the compressed hard sector
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace PairLog

open Moat.Atlas Moat.Chords Moat.Shear
variable {L : ℕ} [NeZero L] {k l q P : Site L}
  {r t w u a b e δ s₀ T B D A d α η : ℝ}
local notation "𝑉" => volume L


variable {v m n : Site L} {σ b₀ : ℝ}

variable {E : Type*} [NormedAddCommGroup E] {U : Site L → Site L → E}
    {F : Site L → Site L → Site L → E}

variable [InnerProductSpace ℂ E]

def expense (a : ℝ) (X : Site L → E) :=
  ∑ k, (1+a*height k^2)*‖X k‖^2

omit [NeZero L] in
theorem single (ha : 0 ≤ a) (y : ℝ) (v z : E) :
    |(⟪v,(y:ℂ) • z⟫_ℂ).re| ≤ √((1+a*y^2)*‖v‖^2) * √(Truncated.symbol a y*‖z‖^2) := by
  have h₀ := Truncated.symbol_pos ha y
  refine ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm ..)).trans ?_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_abs,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),
    Truncated.symbol]
  exact le_of_eq (by field_simp <;> ring)

theorem dual_bound (ha : 0 ≤ a) (X Y : Site L → E) :
    |∑ k, (⟪X k,(g (momentum k):ℂ) • Y k⟫_ℂ).re| ≤
      √(expense a X)*√(∑ k, Truncated.symbol a (g (momentum k))*‖Y k‖^2) := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun k _ =>
    single ha (g (momentum k)) (X k) (Y k)).trans ?_)
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_
  have hv (k : Site L) := sq_sqrt (show 0 ≤ (1+a*g (momentum k)^2)*‖X k‖^2 by positivity)
  have hh (k : Site L) := sq_sqrt (show 0 ≤ Truncated.symbol a (g (momentum k))*‖Y k‖^2 from
    mul_nonneg (Truncated.symbol_pos ha _) (sq_nonneg _))
  simp only [expense,height,sq_abs,hv,hh]

theorem physical_return (ha : 0 ≤ a) (ψ : Wave (Site L)) (hσ : 0 < σ)
    {D : Site L → Site L → Site L → Wave (Site L)}
    (hd : ∀ k l v, D k l v ≠ 0 → σ^2 ≤ sumSq k l v) :
    |pairing D (legs ψ)| ≤ 𝑉 *
      (√(expense a (two (coefficient σ D)))*√(Truncated.cost a ψ)) := by
  have hv := volume_pos L
  rw [←realize ψ hσ hd,abs_mul,abs_of_pos hv]
  exact mul_le_mul_of_nonneg_left (dual_bound ha _ (fun k => mode k ψ)) hv.le

end PairLog
end Moat
