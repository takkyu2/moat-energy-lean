module

public import Moat.RibbonVertical
public import Moat.RibbonHorizontal
public import Moat.TilesStep

/-! # Exact partition of the zone integral by arc and ordinate sign
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Ribbon

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber

structure Regular (F : Momentum → ℝ) : Prop where
  meas : Measurable F
  area : IntegrableOn F zone
  segment : ∀ x, IntegrableOn (fun y => F (x,y)) (Set.Icc (-π) π)

theorem Regular.norm (h : Regular F) : Regular (fun k => ‖F k‖) :=
  ⟨h.meas.norm,h.area.norm,fun x => (h.segment x).norm⟩

theorem Regular.on_side (h : Regular F) (s : Bool) (x : ℝ) :
    IntegrableOn (fun y => F (x,y)) (side s) :=
  (h.segment x).mono_set (side_mem s)

theorem Regular.slices (h : Regular F) (s : Bool) :
    IntegrableOn (slice F s) (Set.Icc (-π) π) := by
  have hi := h.area.mono_set
    (Set.prod_mono (Set.Subset.refl (Set.Icc (-π) π)) (side_mem s))
  rw [IntegrableOn,Measure.volume_eq_prod,←Measure.prod_restrict] at hi
  exact hi.integral_prod_left

theorem Regular.bisect (h : Regular F) (x : ℝ) :
    (∫ y in Set.Icc (-π) π, F (x,y)) = slice F false x + slice F true x := by
  have hd : Disjoint (Set.Icc (-π) 0) (Set.Ioc 0 π) :=
    Set.disjoint_left.mpr fun _ h g => (not_le.mpr g.1) h.2
  have he : Set.Icc (-π) 0 ∪ Set.Ioc 0 π = Set.Icc (-π) π := by
    ext y
    simp only [Set.mem_union,Set.mem_Icc,Set.mem_Ioc]
    grind [pi_pos]
  have hi := h.segment x
  rw [←he] at hi ⊢
  rw [setIntegral_union hd measurableSet_Ioc (hi.mono_set Set.subset_union_left)
    (hi.mono_set Set.subset_union_right),integral_Icc_eq_integral_Ioc,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo,add_comm]
  rfl

theorem partition (h : Regular F)
    (ho : ∀ k ∈ zone, F k ≠ 0 → cos k.1 ∈ Set.Ioo (0:ℝ) 1) :
    (∫ k in zone, F k) = ∑ e : Arc, ∫ x in span e, slice F e.2.2 x := by
  have hi := h.area
  rw [zone,IntegrableOn,Measure.volume_eq_prod,←Measure.prod_restrict] at hi
  rw [zone,Measure.volume_eq_prod,←Measure.prod_restrict,integral_prod _ hi]
  have he (e : Arc) (_ : e ∈ univ) :=
    (h.slices e.2.2).indicator (span_meas e)
  have hc : (fun x => ∫ y in Set.Icc (-π) π, F (x,y)) =ᵐ[MeasureTheory.volume.restrict (Set.Icc (-π) π)]
      (fun x => ∑ e : Arc, (span e).indicator (slice F e.2.2) x) := by
    filter_upwards [ae_restrict_of_ae avoid,ae_restrict_mem measurableSet_Icc] with x hx hx'
    rw [h.bisect,count (H:=slice F) hx hx']
    intro hn s
    unfold slice
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    exact by_contra fun ht => hn (ho (x,y) ⟨hx',side_mem s hy⟩ ht)
  rw [integral_congr_ae hc,integral_finsetSum _ he]
  refine sum_congr rfl fun e _ => ?_
  rw [setIntegral_indicator (span_meas e),Set.inter_eq_self_of_subset_right (span_range e)]

end Ribbon
end Moat
