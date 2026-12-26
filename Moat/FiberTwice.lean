module

public import Moat.FiberCover

/-! # Conversion of the row sum to overlapping arc integrals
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

theorem twice (h : Mesh L α B w ρ) (hv : ∀ k, Fit o α B w ρ k (F k))
    (hx : x ∉ edges) :
    2*stepFn (row F) x ≤ ∑ e, (span e).indicator (stepFn (row F)) x := by
  have hn (e : Arc) : 0 ≤ (span e).indicator (stepFn (row F)) x :=
    Set.indicator_nonneg (fun t _ => step_nonneg (row_pos fun k => (hv k).1) t) x
  by_cases ht : stepFn (row F) x = 0
  · rw [ht,mul_zero]
    exact sum_nonneg fun e _ => hn e
  obtain ⟨e,he,hr⟩ := active h hv hx ht
  have hd : e ≠ reflect e := by
    intro hh
    have hh' : e.2.2 = !e.2.2 := congrArg (fun g : Arc => g.2.2) hh
    cases h : e.2.2 <;> simp [h] at hh'
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ ({e,reflect e} : Finset Arc)) (fun d _ _ => hn d))
  rw [sum_pair hd,Set.indicator_of_mem he,Set.indicator_of_mem hr,two_mul]

theorem cover_sum (h : Mesh L α B w ρ) (hv : ∀ k, Fit o α B w ρ k (F k)) :
    2*(step L)^2 * ∑ k, F k ≤ ∑ e, ∫ x in span e, stepFn (row F) x := by
  have hi : Integrable (stepFn (row F)) := integrable_finsetSum _ fun i _ => step_int _ i
  have he (e : Arc) (_ : e ∈ univ) :=
    hi.indicator (span_meas e)
  have hc : ∫ x, 2*stepFn (row F) x ≤ ∫ x, ∑ e, (span e).indicator (stepFn (row F)) x :=
    integral_mono_ae (hi.const_mul _) (integrable_finsetSum _ he) (avoid.mono fun _ ht => twice h hv ht)
  rw [integral_const_mul,step_sum,integral_finsetSum _ he] at hc
  simp_rw [integral_indicator (span_meas _)] at hc
  refine le_trans (le_of_eq ?_) hc
  rw [Fintype.sum_prod_type]
  simp only [row,←mul_sum]
  ring

end Fiber
end Moat
