module

public import Moat.RayCost
public import Moat.ValveGate

/-! # Combining axial channels without a multiplicity in the principal term
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Ray
open Moat.Spectral Moat.Dual Moat.Mirror
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    {r a b c d t s : ℝ} {ψ : Wave (Site L)} {f g h p q : Site L → ℝ}
    {T U : Mirror.Test I L}

variable {H : J → Site L → ℝ} {A : J → Mirror.Test I L}


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem row_sq (v : J → E) (h : J → ℝ) :
    ‖∑ i, (h i:ℂ) • v i‖^2 =
      ∑ i, ∑ j, (h i*h j)*(⟪v i,v j⟫_ℂ).re := by
  rw [←inner_norm_sq,sum_inner]
  simp only [inner_sum,inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.re_sum,
    Complex.re_ofReal_mul,mul_assoc,mul_left_comm]

theorem axial (v : J → E) (hv : ∀ i j, 0 ≤ (⟪v i,v j⟫_ℂ).re)
    (hh : ∀ i, area (H i) ≤ a) :
    ∑ k, ‖∑ i, (H i k:ℂ) • v i‖^2 ≤ a * ‖∑ i, v i‖^2 := by
  have he (k : Site L) := row_sq v (fun i => H i k)
  simp_rw [he]
  rw [sum_comm,←inner_norm_sq,sum_inner]
  simp only [inner_sum,Complex.re_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [←sum_mul]
  apply mul_le_mul_of_nonneg_right _ (hv i j)
  have hd : 2*∑ k, H i k * H j k ≤ area (H i) + area (H j) := by
    rw [area,area,mul_sum,←sum_add_distrib]
    exact sum_le_sum fun k _ => by linarith only [sq_nonneg (H i k-H j k)]
  linarith only [hd,hh i,hh j]

def aligned (v : J → E) := ∀ i j, 0 ≤ (⟪v i,v j⟫_ℂ).re

omit [Fintype J] in
theorem axis_records {X K : Type} [Fintype X] [Fintype K]
    {F : J → K → X → ℂ} (hf : ∀ i j, i ≠ j → Valve.Apart (F i) (F j)) (v : Wave X) :
    aligned (fun i => LocalTest.occ (F i) v) := by
  intro i j
  by_cases h : i = j
  · subst j; rw [inner_norm_sq]; positivity
  exact (hf i j h).cross v

def quota (r : ℝ) (A : J → Mirror.Test I L) (ψ : Wave (Site L)) :=
  ∑ x, ‖∑ i, A i x (record I r ψ)‖^2

omit [Nonempty I] in
theorem split_load (ht : ∀ x, aligned (fun i => A i x (record I r ψ)))
    (hh : ∀ i, area (H i) ≤ a) :
    loadSq r H A ψ ≤ a * quota r A ψ := by
  rw [loadSq,sum_comm,quota,mul_sum]
  exact sum_le_sum fun x _ => axial (fun i => A i x (record I r ψ)) (ht x) hh

end Ray
end Moat
