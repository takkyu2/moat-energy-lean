module

public import Moat.BarbGap

/-! # Summing the positive omitted source loss over the two indices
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

theorem major (hL : 4 ∣ L) (h : Scale x L α B w) (hd : Tame C d)
    (hc : C ≤ 1/x) (j P : Site L) :
    loss α B w d j P ≤
      16*C^4 * high w C j * (waste α B w P + waste α B w (other P j)) := by
  have h₀ := mul_nonneg (mul_nonneg (by positivity : 0 ≤ 16*C^4) (high_pos w C j))
    (add_nonneg (waste_pos α B w P) (waste_pos α B w (other P j)))
  unfold loss
  by_cases hj : endpoint w d j = 0
  · simp [hj]; exact h₀
  by_cases hn : Far α B w P ∧ Far α B w (other P j)
  · rw [gate,flag,flag,ite_eq_left hn.1,ite_eq_left hn.2,
      show ((1:ℝ)+1)/2-1 = 0 by norm_num,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_div]
    exact h₀
  have he : |gate α B w P (other P j)-1| ≤ 1 := by
    obtain ⟨hl,hu⟩ := gate_bounds α B w P (other P j)
    rw [abs_le];constructor <;> linarith
  have ht : |endpoint w d j * (gate α B w P (other P j)-1)| ≤ C := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) he).trans (hd.bound _)
  rw [high_one h hd hj,←sq_abs,←mul_one_div]
  exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ht 2) (missing_major hL h hd hc hj hn)
    (one_div_nonneg.mpr (e_nonneg ..)) (sq_nonneg _)).trans_eq (by ring)

theorem sum_loss (hL : 4 ∣ L) (h : Scale x L α B w) (hd : Tame C d) (hc : C ≤ 1/x) :
    (∑ j : Site L, ∑ p, loss α B w d j p) ≤
      73728*C^6*wasteBound α B*w^3*𝑽^2 := by
  have hw := h.width
  have hv := volume_pos L
  have ht : 0 ≤ wasteBound α B := by have := h.alpha;have := h.range;unfold wasteBound;positivity
  have hu (j : Site L) : ∑ p, loss α B w d j p ≤
      (16*C^4 * high w C j) * (2*wasteBound α B*w*𝑽) := by
    refine (sum_le_sum fun p _ => major hL h hd hc j p).trans ?_
    rw [←mul_sum,sum_add_distrib,rotated_sum]
    exact mul_le_mul_of_nonneg_left (by linarith only [waste_sum hL h])
      (mul_nonneg (by positivity) (high_pos ..))
  refine (sum_le_sum (s:=univ) (fun j _ => hu j)).trans ?_
  rw [←sum_mul,←mul_sum]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (high_sum h hd.one)
    (by positivity : 0 ≤ 16*C^4)) (by positivity : 0 ≤ 2*wasteBound α B*w*𝑽)).trans_eq
    (by ring)

end Barb
end Moat
