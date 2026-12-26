module

public import Moat.FeatherMajor
public import Moat.FeatherMesh

/-! # A uniform integrable majorant on the entire displacement plane
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Feather

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber Tiles Atlas Ribbon
variable {L : ℕ} [NeZero L]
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

open Offset

theorem row_bound (hL : 4 ∣ L) (h : Scale x L α B w) (hd : Tame (1/x) d)
    (D : Momentum) :
    |sample w (row w (entry (L:=L) x α B w d)) D| ≤ 2*(N D + |d D| * K D) := by
  rw [←assemble h (W:=entry x α B w d) (fun _ _ hn => (active hn).1),
    ←integrated (fun v => |d v|) D,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun e _ => ?_)
  rw [←Real.norm_eq_abs,←integral_const_mul]
  refine norm_integral_le_of_norm_le ((chart_test (fun v => |d v|) e D).const_mul 2) ?_
  filter_upwards [LZ.chart_inside] with u hu
  exact dominate hL h hd e D hu

theorem bound (hL : 4 ∣ L) (h : Scale x L α B w) (hd : Tame (1/x) d)
    (D : Momentum) :
    ‖sample w (loadRow w (row w (entry (L:=L) x α B w d))) D‖ ≤
      8*bill (fun v => |d v|) D := by
  by_cases he : ∃ j : Site L, D ∈ Offset.plane w j
  · obtain ⟨j,hj⟩ := he
    have hh := pow_le_pow_left₀ (abs_nonneg _) (row_bound hL h hd D) 2
    rw [sq_abs,mul_pow,sample_value hj] at hh
    have ht : 1+‖location w j‖ ≤ 2*(1+‖D‖) := by
      linarith only [norm_le_norm_sub_add (location w j) D,close h hj,h.cap 36,norm_nonneg D]
    rw [sample_value hj,loadRow,Real.norm_eq_abs,abs_of_nonneg (by positivity),bill]
    exact (mul_le_mul hh ht (by positivity) (by positivity)).trans_eq (by ring)
  rw [sample_off he,norm_zero]
  exact mul_nonneg (by norm_num) (bill_nonneg ..)

end Feather
end Moat
