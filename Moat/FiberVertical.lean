module

public import Moat.FiberJac

/-! # A change of variables on the two monotone branches of the cosine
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

theorem select {v : ZMod L → ℝ} (hx : stepFn v x ≠ 0) :
    ∃ i, x ∈ cell i ∧ stepFn v x = v i := by
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hx
  have h : x ∈ cell i := by_contra fun hn => hi (Set.indicator_of_notMem hn _)
  refine ⟨i,h,?_⟩
  rw [stepFn,sum_eq_single i,Set.indicator_of_mem h]
  · exact fun j _ hj => Set.indicator_of_notMem (fun hy => hj (cell_unique hy h)) _
  · simp

theorem step_sides (v : ZMod L → ℝ) :
    step L * ∑ i, v i =
      (∫ x in Set.Icc (-π) 0, stepFn v x) + ∫ x in Set.Ioc 0 π, stepFn v x := by
  have ht : Integrable (stepFn v) := integrable_finsetSum _ fun i _ => step_int v i
  have hd : Disjoint (Set.Icc (-π) 0) (Set.Ioc 0 π) :=
    Set.disjoint_left.mpr fun _ h g => (not_le.mpr g.1) h.2
  rw [←step_sum,←setIntegral_union hd measurableSet_Ioc ht.integrableOn ht.integrableOn,
    ←integral_indicator (measurableSet_Icc.union measurableSet_Ioc)]
  have he : (Set.Icc (-π) 0 ∪ Set.Ioc 0 π).indicator (stepFn v) = stepFn v := by
    funext x
    by_cases h : x ∈ Set.Icc (-π) 0 ∪ Set.Ioc 0 π
    · exact Set.indicator_of_mem h _
    rw [Set.indicator_of_notMem h]
    by_contra hn
    obtain ⟨i,hi,_⟩ := select (Ne.symm hn)
    have hv := abs_le.mp (cell_range hi)
    exact h ((le_or_gt x 0).imp (fun g => ⟨hv.1,g⟩) (fun g => ⟨g,hv.2⟩))
  rw [he]

theorem branch {S : Set ℝ} {F v : ℝ → ℝ} (hS : MeasurableSet S) (hi : Set.InjOn cos S)
    (hw : 0 < w) (x : ℝ) (hF : Integrable F) (hp : ∀ y, 0 ≤ F y)
    (hv : Integrable v) (hc : ∀ y, a*v y ≤ |sin y| * F (g (x,y)/w)) :
    a * (∫ y in S, v y) ≤ w * ∫ t, F t := by
  let φ := fun y => g (x,y)/w
  let φ' := fun y => -sin y/w
  have hd (y) (_ : y ∈ S) : HasDerivWithinAt φ (φ' y) S y :=
    (((((hasDerivAt_cos y).const_add (cos x)).sub_const 1).div_const w)).hasDerivWithinAt
  have he : Set.InjOn φ S := by
    intro y hy u hu h
    exact hi hy hu (add_left_cancel (b:=cos y) (a:=cos x)
      (sub_left_inj.mp ((div_left_inj₀ hw.ne').mp h)))
  have h₁ := (integrableOn_image_iff_integrableOn_abs_deriv_smul hS hd he F).mp hF.integrableOn
  have h₂ := setIntegral_le_integral (s:=φ '' S) hF (Eventually.of_forall hp)
  rw [integral_image_eq_integral_abs_deriv_smul hS hd he] at h₂
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ hw.le)
  rw [←integral_const_mul,←integral_const_mul]
  refine setIntegral_mono_on ((hv.const_mul _).integrableOn) (h₁.const_mul w) hS fun y _ => ?_
  simp only [smul_eq_mul,φ',abs_div,abs_neg,abs_of_pos hw]
  rw [←mul_assoc,mul_div_cancel₀ _ hw.ne']
  exact hc y

end Fiber
end Moat
