module

public import Moat.MKSpec
public import Mathlib.Tactic.FunProp

/-! # Measurability for the two cutoff integrals and the profile on the contour
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour MeasureTheory

namespace LZ

theorem zone_compact : IsCompact zone := isCompact_Icc.prod isCompact_Icc

theorem cutoff_measurable (q : Momentum) (a : ℝ) : Measurable (cutoff q a) := by
  have hh : Continuous (h₂ (Q-q)) := by unfold h₂ g; fun_prop
  exact Measurable.ite (measurableSet_lt measurable_const hh.measurable)
    (measurable_const.div hh.measurable) measurable_const

theorem cutoff_integrable (q : Momentum) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (cutoff q a) zone := by
  apply IntegrableOn.of_bound zone_compact.measure_lt_top
    (cutoff_measurable q a).aestronglyMeasurable (1/a^2)
  filter_upwards with k
  rw [Real.norm_eq_abs,cutoff]
  split
  next h =>
    have hh : 0 < h₂ (Q-q) k := lt_trans (by positivity) h
    rw [abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) h.le
  next => simp; positivity

theorem density_measurable : Measurable Contour.density := by
  unfold Contour.density baseWeight sx sy coord
  fun_prop

theorem kRow_measurable : Measurable (Function.uncurry kRow) := by
  have h : Measurable (fun x : (Momentum × Momentum) × ℝ => 1 / a₁ x.1.1 x.1.2 x.2) := by
    unfold a₁ a₀ moved shift grad cost J
    fun_prop
  exact (StronglyMeasurable.integral_prod_right
    (f := fun x : Momentum × Momentum => fun t : ℝ => 1 / a₁ x.1 x.2 t)
    h.stronglyMeasurable).measurable

theorem nRow_measurable : Measurable (Function.uncurry nRow) := by
  have h : Measurable (fun x : (Momentum × Momentum) × ℝ =>
      Zsum x.1.1 x.1.2 x.2 / a₁ x.1.1 x.1.2 x.2) := by
    unfold a₁ a₀ Zsum Z radial moved shift grad cost J
    fun_prop
  exact (StronglyMeasurable.integral_prod_right
    (f := fun x : Momentum × Momentum => fun t : ℝ => Zsum x.1 x.2 t / a₁ x.1 x.2 t)
    h.stronglyMeasurable).measurable

theorem measurable_omega {X : Type} [MeasurableSpace X] {F : X → Momentum → ℝ}
    (h : Measurable (Function.uncurry F)) : Measurable (fun x => omega (F x)) := by
  unfold omega
  apply Finset.measurable_fun_sum
  intro e _
  have hh := h.comp (measurable_fst.prodMk ((continuous_arc e).measurable.comp measurable_snd))
  exact (StronglyMeasurable.integral_prod_right
    (f := fun x : X => fun z : ℝ => Contour.density z * F x (arc e z))
    ((density_measurable.comp measurable_snd).mul hh).stronglyMeasurable).measurable

theorem K_measurable : Measurable K := measurable_omega kRow_measurable
theorem N_measurable : Measurable N := measurable_omega nRow_measurable
theorem dStar_measurable : Measurable dStar := N_measurable.neg.div K_measurable

theorem second_measurable (e : Arc) : Measurable (secondChart e) := by
  have ha := (continuous_arc e).measurable
  have hd := density_measurable
  have hm := dStar_measurable
  unfold secondChart second difference a₁ a₀ Zsum Z radial moved shift grad cost J
  fun_prop

theorem finitePart_measurable (a : ℝ) : Measurable (fun q => finitePart q a) := by
  have hh : Continuous (fun x : Momentum × Momentum => h₂ (Q-x.1) x.2) := by
    unfold h₂ g
    fun_prop
  have hm : Measurable (Function.uncurry (fun q => cutoff q a)) :=
    Measurable.ite (measurableSet_lt measurable_const hh.measurable)
      (measurable_const.div hh.measurable) measurable_const
  have hi := StronglyMeasurable.integral_prod_right
    (ν := MeasureTheory.volume.restrict zone) (f := fun q => cutoff q a) hm.stronglyMeasurable
  exact (hi.measurable.div measurable_const).sub
    (measurable_const.div (measurable_const.mul continuous_J.measurable))

theorem R_arc_measurable (h : Spec.LZ1) (e : Arc) :
    Measurable (fun z => if z ∈ Set.Ioo (0:ℝ) 1 then R (arc e z) else 0) := by
  refine measurable_of_tendsto_metrizable' (𝓝[>] (0:ℝ))
    (f := fun a z => if z ∈ Set.Ioo (0:ℝ) 1 then finitePart (arc e z) a else 0)
    (fun a => Measurable.ite measurableSet_Ioo
      ((finitePart_measurable a).comp (continuous_arc e).measurable) measurable_const) ?_
  apply tendsto_pi_nhds.mpr
  intro z
  by_cases hz : z ∈ Set.Ioo (0:ℝ) 1
  · simpa only [hz,ite_true] using
      (h _ (arc_mem e (Set.Ioo_subset_Icc_self hz)) (J_pos e (Set.Ioo_subset_Ioc_self hz))).2
  · simp only [hz,ite_false]
    exact tendsto_const_nhds

end LZ
end Moat
