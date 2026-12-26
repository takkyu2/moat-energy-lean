module

public import Moat.FiberTwice

/-! # The sharp upper Riemann bound with the original contour normalization
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Fiber
open MeasureTheory Moat.Contour Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L} {k q : Site L} {e : Arc}
    {α δ ε η A B C d ρ w a b c r t x y z u v : ℝ}
open Moat.Chords Moat.Shear
variable {o : Bool} {F : Site L → ℝ}

theorem horizontal (h : Mesh L α B w ρ) (hs : Stable o α B η ρ) (hη : 0 < η)
    (hv : ∀ k, Fit o α B w ρ k (F k)) (e : Arc) :
    (∫ x in span e, stepFn (row F) x) ≤
      (2*w*(1/2+η)*(2*π)^2*π) * ∫ z in Set.Ioo (0:ℝ) 1, Tube.integrand e z := by
  have hd (z : ℝ) (hz : z ∈ Set.Ioo (0:ℝ) 1) :
      HasDerivWithinAt (chart e) (tangent e z).1 (Set.Ioo 0 1) z :=
    (tangent_deriv e hz).1.hasDerivWithinAt
  have hi : Integrable (stepFn (row F)) := integrable_finsetSum _ fun i _ => step_int _ i
  have h₁ := (integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioo hd (injection e) _).mp hi.integrableOn
  have h₂ : IntegrableOn (Tube.integrand e) (Set.Ioo (0:ℝ) 1) := invroot_integrable e
  rw [span,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd (injection e),
    ←integral_const_mul]
  refine setIntegral_mono_on h₁ (h₂.const_mul _) measurableSet_Ioo fun z hz => ?_
  rw [smul_eq_mul,Tube.horizontal_area e hz,mul_assoc]
  refine le_trans (le_of_eq (by ring : _ =
    ((2*π)^2 * Contour.density z) * (J (arc e z)*stepFn (row F) (chart e z)))) ?_
  refine (mul_le_mul_of_nonneg_left (vertical h hs hη hv e hz)
    (mul_nonneg (sq_nonneg _) (density_pos hz).le)).trans_eq ?_
  rw [Tube.integrand]
  ring

theorem total (h : Mesh L α B w ρ) (hs : Stable o α B η ρ) (hη : 0 < η)
    (hv : ∀ k, Fit o α B w ρ k (F k)) :
    ∑ k, F k ≤ ((1/2+η)*phaseI)*w*Moat.volume L := by
  have he := (cover_sum h hv).trans (sum_le_sum fun e _ => horizontal h hs hη hv e)
  rw [←mul_sum] at he
  apply le_of_mul_le_mul_left _ (by have := step_pos L; positivity : 0 < 2*(step L)^2)
  refine he.trans_eq ?_
  have hh : (step L)^2 * Moat.volume L = (2*π)^2 := by
    rw [Moat.volume,←mul_pow,Atlas.width]
  have hi : π * ∑ e, ∫ z in Set.Ioo (0:ℝ) 1, Tube.integrand e z = phaseI := rfl
  rw [←hi,hh.symm]
  ring

end Fiber
end Moat
