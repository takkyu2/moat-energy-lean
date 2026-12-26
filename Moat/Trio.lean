module

public import Moat.LocalWeight

/-! # Three momenta in the high normal term, at fixed total momentum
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


def row (U : Site L → I → ℝ) (P : Site L) (_ : Unit) := U P

def smooth (Z : Finset (Site L)) (U : Site L → I → ℝ) (P : Site L) :=
  blur Z (row U) P ()

def field (U : Site L → I → ℝ) (T : Site L → I → E →ₗ[ℂ] F) (P : Site L) : E →ₗ[ℂ] F :=
  ∑ i, (U P i:ℂ) • fourier (fun y => T y i) P

def chunk (Z : Finset (Site L)) (U : Site L → I → ℝ) (T : Site L → I → E →ₗ[ℂ] F)
    (v : Site L → E) (t a q : Site L) :=
  ∑ i, (U (t+a) i:ℂ) • fourier (fun y => T y i (Lens.strip Z a v q)) (t-q)

def group (Z : Finset (Site L)) (U : Site L → I → ℝ) (T : Site L → I → E →ₗ[ℂ] F)
    (v : Site L → E) (t a : Site L) := ∑ q, chunk Z U T v t a q

theorem field_apply (U : Site L → I → ℝ) (T : Site L → I → E →ₗ[ℂ] F)
    (P : Site L) (v : E) :
    field U T P v = ∑ i, (U P i:ℂ) • fourier (fun y => T y i v) P := by
  simp only [field,fourier,LinearMap.sum_apply,LinearMap.smul_apply]

theorem cell (hz : 0 < (Z.card:ℝ)) (U : Site L → I → ℝ)
    (T : Site L → I → E →ₗ[ℂ] F) (v : Site L → E) (t q : Site L) :
    (Z.card:ℂ) • field (smooth Z U) T (t-q) (v q) =
      ∑ a, chunk Z U T v t a q := by
  rw [field_apply]
  have he := single_piece hz (row U) T v t q ()
  rw [mix_spectrum] at he
  exact he

theorem gather (Z : Finset (Site L)) (U : Site L → I → ℝ)
    (T : Site L → I → E →ₗ[ℂ] F) (v : Site L → E) (t a : Site L) :
    group Z U T v t a = (L:ℂ) • ∑ i, (U (t+a) i:ℂ) •
      fourier (fun y => T y i (synthesize (Lens.strip Z a v) y)) t := by
  rw [group]
  simp only [chunk,fourier_apply (fun y => T y _),smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun q _ => ?_
  rw [smul_comm (L:ℂ),smul_inv_smul₀ (by exact_mod_cast NeZero.ne L)]

end Trio
end Moat
