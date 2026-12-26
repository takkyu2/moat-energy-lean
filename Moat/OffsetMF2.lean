module

public import Moat.OffsetTotal
public import Moat.GaugeLimit

/-! # Finite-box remainder in the three-leg massive square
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

def tail (x α B w C : ℝ) := (10^56*x+368640*C^6*wasteBound α B+42467328*C^8*w)/2
def excess (x α B w C : ℝ) (d : Momentum → ℝ) :=
  error x α B (Balance.mixedChart d)/2 + tail x α B w C

theorem correction (hL : 4 ∣ L) (h : Scale x L α B w) (hd : Profile d)
    (ht : Tame C d) (hc : C ≤ 1/x) :
    |cost3 L α B w d - Gauge.diagonal L α B w - Balance.off d| ≤ excess x α B w C d := by
  have hm := ht.mono hc
  have h₁ := abs_le.mp (mixed_local hL h hd hm)
  have h₂ := abs_le.mp (exchange_remote hL h)
  have h₃ := abs_le.mp (short_total hL h ht hc)
  have h₄ := abs_le.mp (overlap_sum hL h ht hc)
  rw [total hL h hm,recombine h hm,excess,tail]
  apply abs_le.mpr
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2]

theorem estimate (hL : 4 ∣ L) (h : Scale x L α B w) (hr : 0 ≤ r) (ha : 4*α ≤ r^2)
    (hd : Profile d) (ht : Tame C d) (hc : C ≤ 1/x) :
    |cost3 L α B w d - (phaseI*log (1/w) + Balance.price d)| ≤
      Gauge.diagonalError x α B w r + excess x α B w C d := by
  have h₁ := abs_le.mp (Gauge.diagonal_bound hL h hr ha)
  have h₂ := abs_le.mp (correction hL h hd ht hc)
  rw [Balance.price]
  apply abs_le.mpr
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

end Offset
end Moat
