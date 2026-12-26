module

public import Moat.FiberRow

/-! # Counting the two vertical branches in the contour integral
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

def span (e : Arc) := chart e '' Set.Ioo (0:ℝ) 1

def edges : Set ℝ := Set.range (fun e => chart e 0) ∪ Set.range (fun e => chart e 1)

theorem avoid : ∀ᵐ x : ℝ, x ∉ edges :=
  measure_eq_zero_iff_ae_notMem.mp
    (((Set.finite_range _).union (Set.finite_range _)).measure_zero _)

theorem injection (e : Arc) :
    Set.InjOn (chart e) (Set.Ioo (0:ℝ) 1) := by
  intro z hz t ht he
  have h₁ := hz
  have h₂ := ht
  have hc := congrArg cos he
  change cos (arc e z).1 = cos (arc e t).1 at hc
  rw [Tube.first_cos e h₁,Tube.first_cos e h₂] at hc
  have hv : coord z = coord t := by split at hc <;> linarith
  exact (pow_left_inj₀ h₁.1.le h₂.1.le (by decide : (4:ℕ) ≠ 0)).mp
    ((div_left_inj₀ (by norm_num : (2:ℝ) ≠ 0)).mp hv)

theorem span_meas (e : Arc) : MeasurableSet (span e) :=
  measurableSet_Ioo.image_of_continuousOn_injOn (continuous_arc e).fst.continuousOn (injection e)

def reflect (e : Arc) : Arc := (e.1,e.2.1,!e.2.2)

theorem active (h : Mesh L α B w ρ) (hv : ∀ k, Fit o α B w ρ k (F k))
    (hx : x ∉ edges) (ht : stepFn (row F) x ≠ 0) :
    ∃ e, x ∈ span e ∧ x ∈ span (reflect e) := by
  obtain ⟨i,hi,hi'⟩ := select ht
  rw [hi',row] at ht
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul ht)
  obtain ⟨hp,hu⟩ := interior h ((hv _).2 hj).1 hi
  have hq : (x,arccos (1-cos x)) ∈ curve := by
    refine ⟨cell_range hi,?_,?_⟩
    · rw [abs_of_nonneg (arccos_nonneg _)]
      exact arccos_le_pi _
    · change cos x + cos (arccos (1-cos x)) - 1 = 0
      rw [cos_arccos (by linarith) (by linarith)]
      ring
  obtain ⟨e,z,hz,he⟩ := Contour.cover hq
  have h₀ : chart e z = x := congrArg Prod.fst he
  have hz' : z ∈ Set.Ioo (0:ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hz.1 ?_,lt_of_le_of_ne hz.2 ?_⟩
    · intro h
      exact hx (Or.inl ⟨e,h.symm ▸ h₀⟩)
    · intro h
      exact hx (Or.inr ⟨e,h ▸ h₀⟩)
  exact ⟨e,⟨z,hz',h₀⟩,⟨z,hz',h₀⟩⟩

end Fiber
end Moat
