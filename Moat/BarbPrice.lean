module

public import Moat.BarbMissing

/-! # Massive norm of the single-leg tagging error
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Barb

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

open Offset Gauge TripleSquare

local notation "𝑫" => TripleSquare.dispersion (Tiles.mass w)
local notation "𝓩" => zed α B w
local notation "𝜺" => endpointAt w d
local notation "𝓢" => source α B w d
local notation "𝓖" => legs 𝑺 𝑫
variable {A a₁₀ : ℝ} {T : Duet.Kernel L}

theorem exact_split (w α B : ℝ) (d : Momentum → ℝ) :
    TripleSquare.weight 𝑺 (TripleSquare.dispersion (Tiles.mass w))
      (kernel α B w d - reference α B w d) =
      w^2/(6*𝑽^2) * ∑ p : Site L, ∑ k,
        (numerator α B w d p k - legs 𝑺 (source α B w d) p k)^2 /
          legs 𝑺 (TripleSquare.dispersion (Tiles.mass w)) p k := by
  have hv := volume_pos L
  rw [TripleSquare.weight,sum_comm]
  simp only [mul_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun k _ => ?_
  rw [Pi.sub_apply,Pi.sub_apply,kernel,reference_eq,←mul_sub,←sub_div]
  by_cases he : legs 𝑺 (TripleSquare.dispersion (Tiles.mass w)) p k = 0
  · rw [he,zero_mul,mul_zero,div_zero,mul_zero]
  field_simp

theorem estimate (hL : 4 ∣ L) (h : Scale x L α B w) (hd : Tame C d)
    (hc : C ≤ 1/x) :
    TripleSquare.weight 𝑺 𝑫 (kernel α B w d - reference α B w d) ≤
      110592*C^6*wasteBound α B*w^3 := by
  have hw := h.width
  have hv := volume_pos L
  have hh := reduction (L:=L) α B w d
  rw [index hw] at hh
  rw [exact_split]
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ w^2/(6*𝑽^2))).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (sum_loss hL h hd hc) (sq_nonneg w))
    (by norm_num : (0:ℝ) ≤ 9)) (by positivity : 0 ≤ w^2/(6*𝑽^2))).trans_eq ?_
  field_simp
  ring

end Barb
end Moat
