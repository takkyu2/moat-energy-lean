module

public import Moat.OffsetMissing

/-! # Integrated error for the terms involving an endpoint profile outside the main tube
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Offset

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

variable {j i P : Site L} {D v : Momentum} {U : Momentum × ℝ × ℝ}
variable {W : Site L → Site L → ℝ}

variable {d : Momentum → ℝ}

variable {l k p : Site L} {C t₀ δ τ : ℝ}
local notation "𝑺" => Duet.tip L

theorem rotated_sum (j : Site L) (f : Site L → ℝ) :
    ∑ P, f (other P j) = ∑ P, f P := by
  simp_rw [show ∀ P, other P j = other j P from fun P => by rw [other,other,add_comm]]
  exact other_sum j f

theorem short_row (hL : 4 ∣ L) (h : Scale x L α B w) (hd : Tame C d)
    (hc : C ≤ 1/x) (j : Site L) :
    ∑ P, |shortfall α B w d j P| ≤
      (80*C^4 * high w C j) * (2*wasteBound α B*w*𝑽) := by
  refine (sum_le_sum fun P _ => short_bound hL h hd hc j P).trans ?_
  rw [←mul_sum,sum_add_distrib,rotated_sum]
  exact mul_le_mul_of_nonneg_left (by linarith only [waste_sum hL h])
    (mul_nonneg (by positivity) (high_pos ..))

theorem short_total (hL : 4 ∣ L) (h : Scale x L α B w) (hd : Tame C d) (hc : C ≤ 1/x) :
    |avg w (shortfall (L:=L) α B w d)| ≤ 368640*C^6*wasteBound α B := by
  have hw := h.width
  have hv := volume_pos L
  have ht : 0 ≤ wasteBound α B := by have := h.alpha;have := h.range;unfold wasteBound;positivity
  rw [avg,abs_div,abs_of_pos (by positivity : 0 < w^3*𝑽^2),div_le_iff₀ (by positivity)]
  refine (abs_sum_le_sum_abs ..).trans
    ((sum_le_sum fun j _ => (abs_sum_le_sum_abs ..).trans (short_row hL h hd hc j)).trans ?_)
  rw [←sum_mul,←mul_sum]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (high_sum h hd.one)
    (by positivity : 0 ≤ 80*C^4)) (by positivity : 0 ≤ 2*wasteBound α B*w*𝑽)).trans_eq
    (by ring)

end Offset
end Moat
