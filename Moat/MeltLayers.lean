module

public import Moat.MeltPrimitives

/-! # Layer decomposition without any excluded ball for a positive mass
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Melt

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ

variable {a s : ℝ} {q : Momentum}

def green (q : Momentum) (a : ℝ) (k : Momentum) := 1/(h₂ (Q-q) k + a^2)
def slab (q : Momentum) (a : ℝ) (k : Momentum) (s : ℝ) :=
  if radius q k ≤ s then slope a s else 0

theorem green_eq (q : Momentum) (a : ℝ) (k : Momentum) :
    green q a k = 1/((radius q k)^2+a^2) := by rw [green,radius_sq,h₂]

theorem green_continuous (q : Momentum) (ha : 0 < a) : Continuous (green q a) := by
  simp_rw [show green q a = fun k => 1/(radius q k ^ 2 + a^2) from funext (green_eq q a)]
  exact continuous_const.div (((radius_continuous q).pow 2).add continuous_const)
    (fun _ => by dsimp; positivity)

theorem green_integrable (q : Momentum) (ha : 0 < a) : IntegrableOn (green q a) zone :=
  (green_continuous q ha).continuousOn.integrableOn_compact zone_compact

theorem slab_inner (q k : Momentum) (ha : 0 < a) :
    (∫ s in Set.Icc (0:ℝ) 8, slab q a k s) = green q a k - 1/(64+a^2) := by
  have he : slab q a k = (Set.Ici (radius q k)).indicator (slope a) := by
    ext s
    simp [slab,Set.indicator]
  have hs : Set.Icc 0 8 ∩ Set.Ici (radius q k) = Set.Icc (radius q k) 8 := by
    ext s
    simp only [Set.mem_inter_iff,Set.mem_Icc,Set.mem_Ici]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨(radius_nonneg _ _).trans h.1,h.2⟩,h.1⟩⟩
  rw [he,setIntegral_indicator measurableSet_Ici,hs,slope_integral ha (radius_le _ _),green_eq]

theorem slab_outer (q : Momentum) (a s : ℝ) :
    (∫ k in zone, slab q a k s) = area q s * slope a s := by
  have he : (fun k => slab q a k s) =
      {k | radius q k ≤ s}.indicator (fun _ => slope a s) := by
    ext k
    simp [slab,Set.indicator]
  rw [he,setIntegral_indicator (measurableSet_le (radius_continuous q).measurable
    measurable_const),setIntegral_const,smul_eq_mul]
  rfl

theorem slab_integrable (q : Momentum) (ha : 0 < a) :
    Integrable (Function.uncurry (slab q a)) ((MeasureTheory.volume.restrict zone).prod (MeasureTheory.volume.restrict (Set.Icc 0 8))) := by
  have hm : Measurable (Function.uncurry (slab q a)) :=
    Measurable.ite (measurableSet_le ((radius_continuous q).measurable.comp measurable_fst)
      measurable_snd) ((smooth_slope ha).measurable.comp measurable_snd) measurable_const
  have : IsFiniteMeasure (MeasureTheory.volume.restrict zone) :=
    isFiniteMeasure_restrict.mpr zone_compact.measure_lt_top.ne
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 8)).exists_bound_of_continuousOn
    (smooth_slope ha).continuousOn
  refine Integrable.of_bound hm.aestronglyMeasurable |C| ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem measurableSet_Icc)] with x hx
  rw [Function.uncurry,slab]
  split
  · exact (hC x.2 hx).trans (le_abs_self _)
  · rw [norm_zero]; exact abs_nonneg _

theorem green_integral (q : Momentum) (ha : 0 < a) :
    (∫ k in zone, green q a k) = MeasureTheory.volume.real zone / (64+a^2) +
      (∫ s in Set.Ioc (0:ℝ) 8, area q s * slope a s) := by
  have h := integral_integral_swap (slab_integrable q ha)
  have : IsFiniteMeasure (MeasureTheory.volume.restrict zone) :=
    isFiniteMeasure_restrict.mpr zone_compact.measure_lt_top.ne
  simp_rw [slab_inner q _ ha,slab_outer] at h
  rw [integral_sub (green_integrable q ha) (integrable_const _),
    setIntegral_const,smul_eq_mul,integral_Icc_eq_integral_Ioc] at h
  rw [←h]
  ring

end Melt
end Moat
