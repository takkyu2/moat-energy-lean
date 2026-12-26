module

public import Moat.FiberVertical

/-! # A sharp vertical estimate above each horizontal arc point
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

def row (F : Site L → ℝ) (i : ZMod L) := step L * ∑ j, F (i,j)

def chart (e : Arc) (z : ℝ) := (arc e z).1

theorem row_pos (hv : ∀ k, 0 ≤ F k) (i : ZMod L) : 0 ≤ row F i :=
  mul_nonneg (step_pos L).le (sum_nonneg fun _ _ => hv _)

theorem inj_left : Set.InjOn cos (Set.Icc (-π) 0) := by
  intro u hu v hv h
  apply neg_injective
  exact strictAntiOn_cos.injOn
    ⟨by linarith only [hu.2],by linarith only [hu.1]⟩
    ⟨by linarith only [hv.2],by linarith only [hv.1]⟩ (by rwa [cos_neg,cos_neg])

theorem vertical (h : Mesh L α B w ρ) (hs : Stable o α B η ρ) (hη : 0 < η)
    (hv : ∀ k, Fit o α B w ρ k (F k)) (e : Arc) (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    J (arc e z) * stepFn (row F) (chart e z) ≤
      2 * w * ((1/2+η) * (π/√(cost (arc e z)))) := by
  have hp := cost_pos e (Set.Ioo_subset_Ioc_self hz)
  have hm := major_pos o hη hp
  obtain ⟨hi,he⟩ := major_int o η hp
  have hw := h.width
  by_cases hx : stepFn (row F) (chart e z) = 0
  · rw [hx,mul_zero]
    positivity
  obtain ⟨i,hi',hi''⟩ := select hx
  let v := fun j => F (i,j)
  have ht : Integrable (stepFn v) := integrable_finsetSum _ fun j _ => step_int v j
  have hh (y : ℝ) : J (arc e z)*stepFn v y ≤
      |sin y| * major o η (cost (arc e z)) (g (chart e z,y)/w) := by
    by_cases hy : stepFn v y = 0
    · rw [hy,mul_zero]
      exact mul_nonneg (abs_nonneg _) (hm _)
    obtain ⟨j,hj,hj'⟩ := select hy
    rw [hj']
    exact price h hs hη hz hi' hj (hv _)
  rw [hi'',row,step_sides v,mul_add,←he,two_mul w,add_mul]
  exact add_le_add (branch measurableSet_Icc inj_left hw _ hi hm ht hh)
    (branch measurableSet_Ioc (strictAntiOn_cos.injOn.mono Set.Ioc_subset_Icc_self)
      hw _ hi hm ht hh)

end Fiber
end Moat
