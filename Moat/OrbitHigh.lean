module

public import Moat.OrbitPrice

/-! # Only annihilators above the radial cutoff must commute with the compressed operator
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

variable {K : Type} [Fintype K] {m n : K → Site L → ℝ} {c : K → ℝ}

variable {W : K → K → ℝ}

open Chords
variable {R : ℝ}


def High (δ r : ℝ) (T : Site L → J → Mirror.Op I (Site L)) :=
  ∀ y i q, δ ≤ height q → ∀ v : Wave (Site L),
    lower (direction I r q) (T y i (record I r v)) = T y i (record I r (mode q v))

omit [Fintype J] in
theorem high_idle (hr : 1 < r) (ht : ∀ y i, idle r (T y i)) (δ : ℝ) :
    High δ r T :=
  fun y i _ _ _ => commute hr (ht y i) _ _

omit [Nonempty I] in
theorem high_pass (ht : High δ r T) (U : Site L → J → ℝ) (ψ : Wave (Site L))
    (P q : Site L) (hq : δ ≤ height q) :
    lower (direction I r q) (beam r U T ψ P) = beam r U T (mode q ψ) P := by
  simp only [beam,field_apply,fourier,map_sum,map_smul,ht _ _ q hq]

omit [Nonempty I] in
theorem high_swap (ht : High δ r T) (U : Site L → J → ℝ)
    (hh : ∀ q, B q ≠ 0 → δ ≤ height q) (ψ : Wave (Site L)) (k q p : Site L) :
    ⟪lower (direction I r p) ((B q:ℂ) • beam r U T ψ (k+q)),
      lower (direction I r q) ((B p:ℂ) • beam r U T ψ (k+p))⟫_ℂ =
    ⟪field U T (k+q) (source I r B ψ p),field U T (k+p) (source I r B ψ q)⟫_ℂ := by
  by_cases hp : B p = 0
  · simp [hp,source]
  by_cases hq : B q = 0
  · simp [hq,source]
  rw [map_smul,map_smul,high_pass ht _ _ _ _ (hh _ hp),high_pass ht _ _ _ _ (hh _ hq)]
  simp only [map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,source,beam]
  rw [mul_left_comm]

omit [Nonempty I] in
theorem high_price (hr : 1 < r) (ht : High δ r T) (U : Site L → J → ℝ)
    (hh : ∀ q, B q ≠ 0 → δ ≤ height q) (ρ : Site L → ℝ) (ψ : Wave (Site L)) :
    price r U T ρ B ψ =
      r * diagonal r U T ρ B ψ + crossed U T ρ (source I r B ψ) := by
  have he (k : Site L) : ‖outgoing r U T B ψ k‖^2 =
      r * ∑ q, (B q)^2 * ‖beam r U T ψ (k+q)‖^2 +
      ∑ q, ∑ p, (⟪field U T (k+q) (source I r B ψ p),field U T (k+p) (source I r B ψ q)⟫_ℂ).re := by
    rw [outgoing,Dual.create,commutator hr]
    simp only [high_swap ht _ hh,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [price,diagonal,crossed]
  simp only [he,mul_add,sum_add_distrib,mul_sum,mul_left_comm r (ρ _)]

end Orbit
end Moat
