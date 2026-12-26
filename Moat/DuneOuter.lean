module

public import Moat.DuneRemote

/-! # Uniform bound on the discarded exchange
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Dune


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

variable {l k : Site L} {C t₀ δ τ p : ℝ}
local notation "𝑺" => Duet.tip L

open Moat.Offset
local notation "𝑶" => Loam.cut p w
local notation "𝒖" => other P j
local notation "𝑯" => Scale x L (p^6) (1/p) w

theorem exchange_sum (hL : 4 ∣ L) (h : Scale x L (p^6) (1/p) w) (P : Site L) :
    ∑ j, |outside x p w j P| ≤ 8*10^50*x^2*w^2*𝑽 * keep (p^6) (1/p) w P := by
  by_cases hp : Loam.cut p w P
  · refine (sum_le_sum fun j _ => remote_le hL h j P).trans ?_
    rw [←mul_sum,other_sum]
    unfold Offset.major
    rw [←sum_filter,filter_mem_eq_inter,univ_inter,keep,ite_eq_left hp.1]
    exact (mul_le_mul_of_nonneg_left (far_sum hL h hp.1) (by positivity :
      0 ≤ 2*w^2)).trans_eq (by ring)
  simp only [outside,hp,false_and,ite_false,abs_zero,sum_const_zero]
  have hx := h.pos
  have hv := volume_pos L
  exact mul_nonneg (by positivity) (keep_nonneg ..)

theorem exchange_remote (hL : 4 ∣ L) (h : Scale x L (p^6) (1/p) w) :
    |avg w (outside (L:=L) x p w)| ≤ 10^56*x := by
  have hv := volume_pos L
  have hx := h.pos
  have hw := h.width
  rw [avg,abs_div,abs_of_pos (by positivity : 0 < w^3*𝑽^2),div_le_iff₀ (by positivity),
    sum_comm]
  refine (abs_sum_le_sum_abs ..).trans
    ((sum_le_sum fun P _ => (abs_sum_le_sum_abs ..).trans (exchange_sum hL h P)).trans ?_)
  rw [←mul_sum]
  refine (mul_le_mul_of_nonneg_left (keep_count h) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h.bound hw.le) (by norm_num : (0:ℝ) ≤ 6400)) hv.le)
    (by positivity : 0 ≤ 8*10^50*x^2*w^2*𝑽)).trans ?_
  field_simp
  norm_num

end Dune
end Moat
