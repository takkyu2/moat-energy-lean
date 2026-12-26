module

public import Moat.TrioPhase
public import Moat.Ray

/-! # An explicit Fourier ℓ¹ estimate for a smoothed shell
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


def average (μ h : Site L → ℝ) (k : Site L) :=
  ∑ q, μ q * h (k+q)

theorem stationary (μ h : Site L → ℝ) (z : Site L) :
    Ray.hat (average μ h) z = (L:ℂ) * Ray.hat μ (-z) * Ray.hat h z := by
  have hs (q : Site L) :
      ∑ k, conj (plane z k) * (h (k+q):ℂ) = phase z q * Ray.hat h z := by
    simpa only [Ray.hat,fourier,smul_eq_mul] using fourier_shift (fun k => (h k : ℂ)) z q
  rw [Ray.hat,fourier]
  simp only [average,Complex.ofReal_sum,Complex.ofReal_mul,smul_eq_mul,mul_sum,
    mul_left_comm (conj (plane z _)) (↑(μ _))]
  rw [sum_comm,Ray.even,Ray.hat,fourier]
  simp only [←mul_sum,hs,map_sum,smul_eq_mul,map_mul,starRingEnd_self_apply,Complex.conj_ofReal]
  simp only [sum_mul,mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [plane]
  have : (L:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  field_simp

theorem expansion (μ h : Site L → ℝ) : expands (average μ h) (Ray.kernel h μ) := by
  intro k
  have he := synthesis (fun k => (average μ h k:ℂ)) k
  refine he.symm.trans ?_
  refine sum_congr rfl fun z _ => ?_
  rw [smul_eq_mul,← Ray.hat,stationary,Ray.kernel,plane]
  have : (L:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  field_simp

end Trio
end Moat
