module

public import Moat.Sandwich
public import Moat.Wide
public import Moat.LZFirst

/-! # Unconditional convergence and definition of all the coefficients (LZ1)–(LZ3)
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour MeasureTheory

namespace LZ


theorem lz1 : Spec.LZ1 := by
  intro q hq hj
  refine ⟨fun _ ha => cutoff_integrable q ha,?_⟩
  have ha := Mid.sharp_area hq hj
  have hb := Mid.wide_area hq hj
  rw [R_eq ha hb hj]
  exact finitePart_limit ha hb hj

theorem finite_bound (q : Momentum) (hq : q ∈ curve) (hj : 0 < J q) :
    |R q| ≤ residualC * (1+|log (J q)|) / J q :=
  R_bound (Mid.sharp_area hq hj) (Mid.wide_area hq hj) hj

theorem first_integrable (e : Arc) : Integrable (firstChart e) chartMeasure :=
  first_of_finitePart lz1 residualC_pos.le finite_bound e

theorem lz3 : Spec.LZ3 := fun e => ⟨first_integrable e,second_integrable e⟩

theorem constants : Spec.LZ1 ∧ Spec.LZ2 ∧ Spec.LZ3 := ⟨lz1,lz2,lz3⟩

end LZ

/-- All constants use the specified integrals and the coupling alone. -/
theorem coefficients :
    0 < phaseI ∧ 0 < contactD ∧ Spec.LZ1 ∧ Spec.LZ2 ∧ Spec.LZ3 ∧
    ∀ u : Repulsion, Bstar u = 2*(LZ.B₁+LZ.B₂)/phaseI + phaseI*contactD*u.inverse :=
  ⟨phaseI_pos,contactD_pos,LZ.lz1,LZ.lz2,LZ.lz3,fun _ => rfl⟩

theorem fixed_shift {u : ℝ} (hu : 0 < u) :
    Bstar (.finite u hu) - Bstar .hard = phaseI*contactD/u ∧
    Bstar .hard < Bstar (.finite u hu) := by
  have h : Bstar (.finite u hu) - Bstar .hard = phaseI*contactD/u := by
    simp [Bstar,Repulsion.inverse,Repulsion.strength,div_eq_mul_inv]
  exact ⟨h,sub_pos.mp (h.symm ▸ div_pos (mul_pos phaseI_pos contactD_pos) hu)⟩

end Moat
