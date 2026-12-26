module

public import Moat.PlumeScale

/-! # The completed-square baseline and both exact error identities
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

def base (L : ℕ) [NeZero L] (α B w A t : ℝ) (d : Momentum → ℝ) (b : ℝ) :=
  A^2 * (t^4*w*(share L α B w false+2*share L α B w true) -
    t^2*w^3*(cost3 L α B w d + b*trace L α B w d/2))

theorem hard (hL : 4 ∣ L) (h : Scale x L α B w) (hd : Tame (1/x) d)
    (hu : Duet.Full 𝑺 U) :
    Duet.expense 𝑺 𝒇 U + TripleSquare.weight 𝑺 (Tiles.mass w) U =
      base L α B w A t d 0 + TripleSquare.weight 𝑺 𝑫 (U-𝑼) +
        TripleSquare.pairing 𝒚 (Duet.residual t 𝒇 U) := by
  rw [TripleSquare.hard (positive w) (compatible hL h hd A t) hu,
    kinetic h.width,linear hL h hd,dual h.width,base]
  ring

theorem finite (hL : 4 ∣ L) (h : Scale x L α B w) (hd : Tame (1/x) d)
    (hu : Duet.Full 𝑺 U) (hv : 0 < v) :
    Duet.expense 𝑺 𝒇 U + TripleSquare.weight 𝑺 (Tiles.mass w) U +
        v/2*Duet.first (Duet.residual t 𝒇 U) =
      base L α B w A t d v⁻¹ + TripleSquare.weight 𝑺 𝑫 (U-𝑼) +
        v/2*Duet.first (Duet.residual t 𝒇 U + v⁻¹ • 𝒚) := by
  rw [TripleSquare.finite hv (positive w) (compatible hL h hd A t) hu,
    kinetic h.width,linear hL h hd,dual h.width,contact h.width,base]
  ring

end Plume
end Moat
