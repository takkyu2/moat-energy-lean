module

public import Moat.GaugeCell

/-! # Sharp leading normalization and both half-energies for the lattice cutoff
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Gauge

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber Tiles Atlas Ribbon
variable {L : ℕ} [NeZero L] {K : Site L}
local notation "𝑽" => Moat.volume L
variable {α B ρ : ℝ} {f : Site L → ℝ}
set_option exponentiation.threshold 5000

open Chords
open Shear hiding Arc
open Drift hiding step radial
variable {u : ℝ × ℝ} {q k : Momentum} {a b c d r m : ℝ}

variable {G : Momentum → ℝ → ℝ} {H : ℝ × ℝ → ℝ} {o : Bool}

theorem principal_minor : minor principal := by
  intro q hq t
  unfold principal
  rw [abs_of_pos (by positivity : 0 < 1/(t^2+cost q))]

theorem principal_accurate (x α B w : ℝ) (L : ℕ) [NeZero L] :
    Accurate x α B w (pick (L:=L) α B w principal) principal := by
  refine ⟨trim_support _ _ _ _,?_⟩
  intro e u K h
  rw [pick_value h.support]
  exact ⟨minor_bound h principal_minor,(cell_pair h).green.trans h.mono⟩

theorem half_accurate (x α B w : ℝ) (L : ℕ) [NeZero L] (o : Bool) :
    Accurate x α B w (pick (L:=L) α B w (half o)) (half o) := by
  refine ⟨trim_support _ _ _ _,?_⟩
  intro e u K h
  rw [pick_value h.support]
  exact ⟨minor_bound h (half_minor o),((cell_pair h).part_diff o).trans h.mono⟩

theorem contact_accurate (x α B w : ℝ) (L : ℕ) [NeZero L] :
    Accurate x α B w (pick (L:=L) α B w contact) contact := by
  refine ⟨trim_support _ _ _ _,?_⟩
  intro e u K h
  rw [pick_value h.support]
  refine ⟨?_,(cell_pair h).square.trans h.mono⟩
  have hc := h.pos.trans_le (cell_pair h).left
  unfold contact Z
  rw [abs_of_nonneg (sq_nonneg _)]
  exact (pow_le_one₀ (radial_pos hc _).le (radial_le_one hc _)).trans
    ((one_le_div (pow_pos h.pos _)).mpr (h.cap 10))

def leadError (x r B : ℝ) := 8*(x^6*π) + 8*(2*π*r + 4*π/B)

theorem normalization (h : Scale x L α B w) (hr : 0 ≤ r) (ha : 4*α ≤ r^2) :
    |normAvg w (pick (L:=L) α B w principal) - phaseI| ≤ leadError x r B := by
  rw [←principal_chart.2]
  exact Ribbon.rate h (principal_accurate ..) principal_minor principal_chart.1 hr ha

theorem half_energy (h : Scale x L α B w) (hr : 0 ≤ r) (ha : 4*α ≤ r^2) (o : Bool) :
    |normAvg w (pick (L:=L) α B w (half o)) - phaseI/2| ≤ leadError x r B := by
  rw [←(half_chart o).2]
  exact Ribbon.rate h (half_accurate ..) (half_minor o) (half_chart o).1 hr ha

theorem contact_energy (h : Scale x L α B w) :
    |normAvg w (pick (L:=L) α B w contact) - contactD*phaseI^2| ≤
      8*(x^6*π) + deficit α B contact := by
  rw [←contact_chart.2]
  exact Ribbon.compare h (contact_accurate ..) contact_chart.1

end Gauge
end Moat
