module

public import Moat.Orbit

/-! # The exact diagonal and crossed terms of the creation cost
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Orbit
open Moat.Trio Moat.Mirror Moat.Spectral
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    {U : Site L → J → ℝ} {T : Site L → J → Mirror.Op I (Site L)}
    {Z : Finset (Site L)} {ψ : Wave (Site L)} {ρ B f : Site L → ℝ}
    {r s d a b A M D δ : ℝ}


def diagonal (r : ℝ) (U : Site L → J → ℝ) (T : Site L → J → Mirror.Op I (Site L))
    (ρ B : Site L → ℝ) (ψ : Wave (Site L)) :=
  ∑ k, ρ k * ∑ q, (B q)^2 * ‖beam r U T ψ (k+q)‖^2

def price (r : ℝ) (U : Site L → J → ℝ) (T : Site L → J → Mirror.Op I (Site L))
    (ρ B : Site L → ℝ) (ψ : Wave (Site L)) :=
  ∑ k, ρ k * ‖outgoing r U T B ψ k‖^2

omit [Nonempty I] in
theorem commutator (hr : 1 < r) (v : Site L → Wave (Space I (Site L))) :
    (∑ q, ∑ p, (overlap (direction I r q) (direction I r p) * ⟪v q,v p⟫_ℂ).re)
      = r * ∑ q, ‖v q‖^2 := by
  simp only [grammar I hr,ite_mul,zero_mul,apply_ite Complex.re,Complex.zero_re,sum_ite_eq,
    mem_univ,ite_true,Complex.re_ofReal_mul,inner_norm_sq,mul_sum]

theorem ordered (hr : 1 < r) (ht : ∀ y i, idle r (T y i)) (U : Site L → J → ℝ)
    (B : Site L → ℝ) (ψ : Wave (Site L)) (k : Site L) :
    ‖outgoing r U T B ψ k‖^2 =
      r * ∑ q, (B q)^2 * ‖beam r U T ψ (k+q)‖^2 +
      ∑ q, ∑ p, (⟪field U T (k+q) (source I r B ψ p),field U T (k+p) (source I r B ψ q)⟫_ℂ).re := by
  rw [outgoing,Dual.create,commutator hr]
  simp only [swapped hr ht,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem price_eq (hr : 1 < r) (ht : ∀ y i, idle r (T y i)) (U : Site L → J → ℝ)
    (ρ B : Site L → ℝ) (ψ : Wave (Site L)) :
    price r U T ρ B ψ =
      r * diagonal r U T ρ B ψ + crossed U T ρ (source I r B ψ) := by
  rw [price,diagonal,crossed]
  simp only [ordered hr ht,mul_add,sum_add_distrib,mul_sum,mul_left_comm r (ρ _)]

end Orbit
end Moat
