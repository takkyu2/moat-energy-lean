module

public import Moat.BristleBill

/-! # Every retained lattice point meets a regular radial chart
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bristle
open Contour Chords Fiber Ribbon Offset Tiles
open Shear hiding Arc
open LZ
variable {L : ℕ} [NeZero L] {i j p q k l : Site L}
    {x a w s t r δ b u m A β V : ℝ} {d : Momentum → ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
local notation "𝑫" => TripleSquare.dispersion (Tiles.mass w)
local notation "𝓖" => TripleSquare.legs 𝑺 𝑫
local notation "𝓩" => Gauge.zed (2*a) (1/a) w
set_option exponentiation.threshold 5000

local notation "𝜺" => endpointAt w d
local notation "𝓡" => TripleSquare.resolvent 𝑺 𝑫
local notation "𝓔" => TripleSquare.exchange 𝑺 𝑫
local notation "𝓟" => Gauge.pick (2*a) (1/a) w Gauge.principal
local notation "𝓕" => Far (2*a) (1/a) w
variable {C : ℝ}

open MeasureTheory

theorem meet (h : Frame x L a w) (hp : 𝓕 p) :
    ∃ e u, Hit x L (2*a) (1/a) w e u p := by
  let f : Site L → ℝ := fun k => if p = k then 1 else 0
  have he (k) (hk : f k ≠ 0) : p = k := by
    simpa [f] using hk
  have hf (k) (hk : f k ≠ 0) : 𝓕 k := (he k hk) ▸ hp
  by_contra hn
  have hz (e : Contour.Arc) : ∫ u, grid e w f u ∂chartMeasure = 0 := by
    refine (integral_congr_ae (g:=fun _ => 0) ?_).trans (integral_zero ..)
    filter_upwards [chart_inside] with u hu
    by_contra ht
    obtain ⟨k,hk⟩ := grid_hit h.toScale hu hf ht
    have he' : f k ≠ 0 := by
      rw [hk.value] at ht
      exact right_ne_zero_of_mul ht
    exact hn ⟨e,u,(he k he').symm ▸ hk⟩
  have hh := coarea h.mesh hf
  have hv := volume_pos L
  have hw := h.width
  simp_rw [hz] at hh
  simp [f,hv.ne',hw.ne'] at hh

end Bristle
end Moat
