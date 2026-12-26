module

public import Moat.Sublevel
public import Mathlib.MeasureTheory.Integral.Prod

/-! # A planar estimate by the diameters of the projection and the fibers
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour MeasureTheory

namespace LZ

namespace Mid

local notation "𝕍" => MeasureTheory.volume

theorem volume_zone : MeasureTheory.volume.real zone = (2*π)^2 := by
  rw [measureReal_def,zone,Measure.volume_eq_prod,Measure.prod_prod,ENNReal.toReal_mul,
    ←measureReal_def,Real.volume_real_Icc,max_eq_left (by linarith [pi_pos])]
  ring

theorem width_bound {S : Set ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ S, ∀ y ∈ S, |x-y| ≤ r) : MeasureTheory.volume.real S ≤ 2*r := by
  rcases S.eq_empty_or_nonempty with he|⟨y,hy⟩
  · rw [he,measureReal_empty]; positivity
  have ht : S ⊆ Set.Icc (y-r) (y+r) := by
    intro x hx
    have := abs_le.mp (h x hx y hy)
    constructor <;> linarith
  apply (measureReal_mono ht isCompact_Icc.measure_lt_top.ne).trans
  rw [Real.volume_real_Icc,max_eq_left (by linarith)]
  linarith

theorem area_fibers {S : Set Momentum} {w r : ℝ} (hs : MeasurableSet S) (hz : S ⊆ zone)
    (hw : 0 ≤ w) (hr : 0 ≤ r) (hp : ∀ x ∈ S, ∀ y ∈ S, |x.1-y.1| ≤ w)
    (hf : ∀ x ∈ S, ∀ y ∈ S, x.1 = y.1 → |x.2-y.2| ≤ r) :
    MeasureTheory.volume.real S ≤ 2*w*(2*r) := by
  rcases S.eq_empty_or_nonempty with he|⟨p,hp₀⟩
  · rw [he,measureReal_empty]; positivity
  let H := Set.Icc (p.1-w) (p.1+w)
  have hm : MeasurableSet H := measurableSet_Icc
  have hg : Integrable (H.indicator (fun _ => 2*r)) :=
    (integrable_indicator_iff hm).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have hi : Integrable (S.indicator (1 : Momentum → ℝ)) ((𝕍 : Measure ℝ).prod 𝕍) :=
    (integrable_indicator_iff hs).mpr
      (integrableOn_const (lt_of_le_of_lt (measure_mono hz) zone_compact.measure_lt_top).ne)
  have he : MeasureTheory.volume.real S = (∫ x : ℝ, ∫ y : ℝ, S.indicator 1 (x,y)) := by
    rw [←integral_indicator_one hs]
    exact integral_prod _ hi
  rw [he]
  apply le_trans (b := ∫ x, H.indicator (fun _ => 2*r) x)
  · apply integral_mono hi.integral_prod_left hg
    intro x
    let u : ℝ → Momentum := fun y => (x,y)
    have hy : MeasurableSet (u ⁻¹' S) := hs.preimage (by unfold u; fun_prop)
    have h₁ : (∫ y : ℝ, S.indicator 1 (x,y)) = MeasureTheory.volume.real (u ⁻¹' S) := by
      rw [←integral_indicator_one hy]
      rfl
    dsimp only
    rw [h₁]
    by_cases hx : x ∈ H
    · rw [Set.indicator_of_mem hx]
      exact width_bound hr (fun a ha b hb => hf _ ha _ hb rfl)
    · have hh : u ⁻¹' S = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro y hy'
        have h := abs_le.mp (hp (x,y) hy' p hp₀)
        dsimp at h
        exact hx ⟨by linarith,by linarith⟩
      rw [Set.indicator_of_notMem hx,hh,measureReal_empty]
  · rw [integral_indicator_const _ hm,smul_eq_mul,Real.volume_real_Icc,
      max_eq_left (by linarith)]
    exact le_of_eq (by ring)

theorem area_fibers' {S : Set Momentum} {w r : ℝ} (hs : MeasurableSet S) (hz : S ⊆ zone)
    (hw : 0 ≤ w) (hr : 0 ≤ r) (hp : ∀ x ∈ S, ∀ y ∈ S, |x.2-y.2| ≤ w)
    (hf : ∀ x ∈ S, ∀ y ∈ S, x.2 = y.2 → |x.1-y.1| ≤ r) :
    MeasureTheory.volume.real S ≤ 2*w*(2*r) := by
  have h := area_fibers (hs.preimage measurable_swap)
    (fun p (h : p.swap ∈ S) => ⟨(hz h).2,(hz h).1⟩) hw hr
    (fun x hx y hy => hp _ hx _ hy) (fun x hx y hy => hf _ hx _ hy)
  have hm : MeasurePreserving (Prod.swap : Momentum → Momentum) 𝕍 𝕍 :=
    ⟨measurable_swap,Measure.prod_swap⟩
  rwa [measureReal_def,hm.measure_preimage hs.nullMeasurableSet] at h

end Mid
end LZ
end Moat
