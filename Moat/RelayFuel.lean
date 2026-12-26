module

public import Moat.RelayRestrict
public import Moat.OrbitIntegral

/-! # Bounding the compressed commutator by a physical-space sum over the entire list
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Relay
open Moat.Mirror
variable {X I : Type} [Fintype X] [Fintype I] [Nonempty I] {r : ℝ}

open Moat.Chords Moat.Spectral
variable {L : ℕ} [NeZero L] {J K : Type} [Fintype J] [Fintype K] {i : I}
    {δ a b d D M : ℝ} {f : Site L → ℝ} {ψ : Wave (Site L)}
    {U : Site L → J → ℝ} {T : Site L → J → Op I (Site L)}
    {V : Site L → K → Op I (Site L)}


open Orbit Trio

theorem unchanged (hr : 1 < r) (U : Site L → J → ℝ)
    (T : Site L → J → Op I (Site L)) (F : Site L → Site L → ℝ) (ψ : Wave (Site L)) :
    Orbit.test r U (reduce r T) F ψ = Orbit.test r U T F ψ := by
  simp only [Orbit.test,line,Mirror.pair,reduce_same hr]

def energy (r : ℝ) (T : Site L → J → Op I (Site L)) (ψ : Wave (Site L)) :=
  ∑ y, ∑ j, ‖T y j (record I r ψ)‖^2

omit [Nonempty I] in
theorem pointwise (r : ℝ) (U : Site L → J → ℝ) (T : Site L → J → Op I (Site L))
    (ψ : Wave (Site L)) (P : Site L) :
    ‖beam r U T ψ P‖^2 ≤ (∑ j, U P j ^ 2) *
      ∑ j, ‖fourier (fun y => T y j (record I r ψ)) P‖^2 := by
  rw [beam,field_apply]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans ?_
  simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  simpa only [sq_abs] using sum_mul_sq_le_sq_mul_sq univ (fun j => |U P j|)
    (fun j => ‖fourier (fun y => T y j (record I r ψ)) P‖)

omit [Nonempty I] in
theorem fuel_bound (hu : ∀ P, pairSum δ P * ∑ j, U P j ^ 2 ≤ D)
    (r : ℝ) (T : Site L → J → Op I (Site L)) (ψ : Wave (Site L)) :
    fuel δ r U T ψ ≤ D * energy r T ψ := by
  have he : energy r T ψ =
      ∑ P, ∑ j, ‖fourier (fun y => T y j (record I r ψ)) P‖^2 := by
    rw [energy,sum_comm]
    conv => rhs;rw [sum_comm]
    simp_rw [parseval]
  rw [fuel,he,mul_sum]
  refine sum_le_sum fun P _ => ?_
  have hn : 0 ≤ pairSum δ P := by
    have := volume_pos L
    rw [pairSum]
    exact div_nonneg (sum_nonneg fun _ _ => by rw [Trio.inverse]; positivity) this.le
  refine (mul_le_mul_of_nonneg_left (pointwise r U T ψ P) hn).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (hu P) (sum_nonneg fun _ _ => sq_nonneg _)

theorem fuel_reduce (hr : 1 < r) (hu : ∀ P, pairSum δ P * ∑ j, U P j ^ 2 ≤ D)
    (hD : 0 ≤ D) (T : Site L → J → Op I (Site L)) (ψ : Wave (Site L)) :
    fuel δ r U (reduce r T) ψ ≤ D * energy r T ψ := by
  refine (fuel_bound hu r _ ψ).trans (mul_le_mul_of_nonneg_left ?_ hD)
  exact sum_le_sum fun y _ => sum_le_sum fun j _ =>
    pow_le_pow_left₀ (norm_nonneg _) (decrease hr (T y j (record I r ψ))) 2

end Relay
end Moat
