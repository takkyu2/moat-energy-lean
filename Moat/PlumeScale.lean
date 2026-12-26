module

public import Moat.PlumePair
public import Moat.PlumeContact

/-! # Normalizations in the physical two- and three-body coefficients
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Plume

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

open Offset Gauge
variable {a₀ A v : ℝ} {U : Duet.Kernel L}
local notation "𝑫" => TripleSquare.dispersion (Tiles.mass w)
local notation "𝒇" => pair α B w A t
local notation "𝒚" => force α B w A t d
local notation "𝑵" => norm L α B w
local notation "𝑯" => share L α B w
local notation "𝑿" => trace L α B w d
local notation "𝑴" => cost3 L α B w d
local notation "𝑼" => TripleSquare.dual 𝑺 𝑫 𝒚

theorem kinetic (hw : 0 < w) (α B A t : ℝ) :
    Duet.first (Duet.push (pair (L:=L) α B w A t)) = A^2*t^4*w*share L α B w false := by
  have he (P : Site L) : Duet.push (pair α B w A t) P ^ 2 =
      (A*t^2/(w*𝑽))^2 * (w^2*pick α B w (half false) P) := by
    rw [Duet.push,pair,mul_left_comm,mul_pow,half_false hw]
  have hv := volume_pos L
  simp only [Duet.first,he,←mul_sum,share,normAvg]
  field_simp

theorem linear (hL : 4 ∣ L) (h : Scale x L α B w) (hd : Tame (1/x) d) (A t : ℝ) :
    2*t*TripleSquare.pairing (force (L:=L) α B w A t d) (pair α B w A t) =
      2*A^2*t^4*w*share L α B w true := by
  have he (P : Site L) : force α B w A t d P * pair α B w A t P =
      (A*t*w/𝑽 * (A*t^2/(w*𝑽))) * pick α B w (half true) P := by
    rw [force,pair,mul_mul_mul_comm,half_true hL h hd]
  have hv := volume_pos L
  have hw := h.width
  simp only [TripleSquare.pairing,he,←mul_sum,share,normAvg]
  field_simp

theorem contact (hw : 0 < w) :
    Duet.first (force (L:=L) α B w A t d) = A^2*t^2*w^3*𝑿 := by
  have hv := volume_pos L
  simp only [Duet.first,force,mul_pow,←mul_sum,trace,normAvg]
  field_simp

theorem homogeneity (Q : Site L) (D f : Site L → ℝ) (a : ℝ) :
    TripleSquare.dualCost Q D (fun P => a*f P) = a^2*TripleSquare.dualCost Q D f := by
  have he (P K : Site L) : TripleSquare.legs Q (fun P => a*f P) P K =
      a*TripleSquare.legs Q f P K := by simp [TripleSquare.legs,mul_add]
  simp only [TripleSquare.dualCost,he,mul_pow,mul_div_assoc,←mul_sum]

theorem dual (hw : 0 < w) :
    TripleSquare.dualCost 𝑺 𝑫 𝒚 = A^2*t^2*w^3*𝑴 := by
  have hv := volume_pos L
  unfold force
  rw [homogeneity,cost3]
  field_simp

end Plume
end Moat
