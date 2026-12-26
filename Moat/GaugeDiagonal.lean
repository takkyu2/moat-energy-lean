module

public import Moat.GaugeRemainder

/-! # The massive finite part in the diagonal of the actual trimer dual cost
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

def zed (α B w : ℝ) (K : Site L) := pick α B w Z K
def diagonal (L : ℕ) [NeZero L] (α B w : ℝ) :=
  normAvg w (fun K : Site L => zed α B w K ^ 2 * row w K) / 2

omit [NeZero L] in
theorem zed_sq (α B w : ℝ) (K : Site L) : zed α B w K ^ 2 = pick α B w contact K := by
  unfold zed pick trim contact
  split <;> simp

omit [NeZero L] in
theorem zed_main (α B w : ℝ) (K : Site L) :
    zed α B w K ^ 2 * mainTerm w (momentum K) =
      (4*log (1/w))*pick α B w (half true) K := by
  unfold zed pick trim half part mainTerm Z
  simp only [↓reduceIte]
  split <;> ring

theorem split_diag (L : ℕ) [NeZero L] (α B w : ℝ) :
    diagonal L α B w =
      (4*log (1/w)*normAvg w (pick (L:=L) α B w (half true)) +
        normAvg w (residual (L:=L) α B w)) / 2 := by
  have he (K : Site L) : zed α B w K ^ 2 * row w K =
      (4*log (1/w))*pick α B w (half true) K + residual α B w K := by
    rw [←zed_main,residual,←zed_sq,remainder]
    ring
  unfold diagonal normAvg
  simp_rw [he]
  rw [sum_add_distrib,←mul_sum]
  ring

def diagonalError (x α B w r : ℝ) :=
  2*|log (1/w)| * leadError x r B + (8*(x^6*π)+deficit α B constant)/2

theorem diagonal_bound (hL : 4 ∣ L) (h : Scale x L α B w) (hr : 0 ≤ r) (ha : 4*α ≤ r^2) :
    |diagonal L α B w - (phaseI*log (1/w) + Balance.massive)| ≤ diagonalError x α B w r := by
  have h₁ := half_energy h hr ha true
  have h₂ := Ribbon.compare h (residual_accurate x α B w hL) constant_integrable
  rw [constant_total] at h₂
  rw [diagonalError,split_diag]
  refine le_trans (b:=|2*log (1/w)*(normAvg w (pick (L:=L) α B w (half true)) - phaseI/2) +
    (normAvg w (residual (L:=L) α B w) - 2*Balance.massive)/2|) (le_of_eq ?_) ?_
  · congr 1
    ring
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
    (div_le_div_of_nonneg_right h₂ (by norm_num))

end Gauge
end Moat
