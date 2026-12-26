module

public import Moat.RibbonChart

/-! # Exact coarea of either parity lattice with a signed weight in a retained tube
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

open Fiber Tiles Atlas
variable {L : ℕ} [NeZero L] {K : Site L}
local notation "𝑽" => Moat.volume L
variable {α B ρ : ℝ} {f : Site L → ℝ}
set_option exponentiation.threshold 5000

theorem paint_meas (f : Site L → ℝ) : Measurable (paint f) :=
  Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator (tile_measurable i)

theorem paint_regular (f : Site L → ℝ) : Regular (paint f) := by
  refine ⟨paint_meas f,paint_integrable f,?_⟩
  intro x
  refine integrable_finsetSum univ fun i _ => ?_
  let S := (fun y : ℝ => (x,y)) ⁻¹' Tiles.tile i
  have hs : MeasurableSet S := (measurable_const.prodMk measurable_id) (tile_measurable i)
  have he : (fun y => (Tiles.tile i).indicator (fun _ => f i) (x,y)) =
      S.indicator (fun _ => f i) := by
    ext y
    simp [Set.indicator,S]
  rw [he]
  exact (integrableOn_const isCompact_Icc.measure_lt_top.ne).indicator hs

theorem selected {k : Momentum} (hne : paint f k ≠ 0) :
    ∃ K, k ∈ Tiles.tile K ∧ f K ≠ 0 := by
  obtain ⟨K,_,hK⟩ := exists_ne_zero_of_sum_ne_zero hne
  have hh : k ∈ Tiles.tile K := by_contra fun hn => hK (Set.indicator_of_notMem hn _)
  exact ⟨K,hh,by rwa [←paint_value f hh]⟩

def grid (e : Arc) (w : ℝ) (f : Site L → ℝ) := sample e w (paint f)

theorem grid_integrable (e : Arc) (hw : 0 < w) (f : Site L → ℝ) :
    Integrable (grid e w f) chartMeasure :=
  sample_integrable (paint_regular f) e hw

theorem coarea (h : Mesh L α B w ρ) (hf : ∀ K, f K ≠ 0 → Far α B w K) :
    (∑ K, f K)/(w*𝑽) = ∑ e : Arc, ∫ u, grid e w f u ∂chartMeasure := by
  have ho (k : Momentum) (_ : k ∈ zone) (hk : paint f k ≠ 0) : cos k.1 ∈ Set.Ioo (0:ℝ) 1 := by
    obtain ⟨⟨i,j⟩,hi,hj⟩ := selected hk
    exact interior h (hf (i,j) hj) hi.1
  unfold grid
  rw [←sum_formula (paint_regular f) h.width ho,mul_comm w 𝑽,
    ←div_div,←Tiles.average f]
  ring

end Ribbon
end Moat
