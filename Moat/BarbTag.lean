module

public import Moat.LoomPrice
public import Moat.PlumeBase

/-! # Distributing the endpoint response equally to the two retained-leg indicators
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

def flag (α B w : ℝ) (p : Site L) : ℝ := if Far α B w p then 1 else 0
def gate (α B w : ℝ) (p q : Site L) := (flag α B w p + flag α B w q)/2
def numerator (α B w : ℝ) (d : Momentum → ℝ) (p q : Site L) :=
  let r := 𝑺-p-q
  legs 𝑺 (zed α B w) p q +
  (endpointAt w d p*gate α B w q r + endpointAt w d q*gate α B w p r +
    endpointAt w d r*gate α B w p q)
def kernel (α B w : ℝ) (d : Momentum → ℝ) (p q : Site L) :=
  w/𝑽^2 * (numerator α B w d p q / legs 𝑺 (TripleSquare.dispersion (Tiles.mass w)) p q)

def reference (α B w : ℝ) (d : Momentum → ℝ) : Duet.Kernel L :=
  TripleSquare.dual 𝑺 (TripleSquare.dispersion (Tiles.mass w)) (Plume.force α B w 1 1 d)

omit [NeZero L] in
theorem flag_iff (p : Site L) : flag α B w p = 1 ↔ Far α B w p := by
  simp [flag]

omit [NeZero L] in
theorem gate_comm (α B w : ℝ) (p q : Site L) : gate α B w p q = gate α B w q p := by
  rw [gate,gate,add_comm]

omit [NeZero L] in
theorem gate_bounds (α B w : ℝ) (p q : Site L) : gate α B w p q ∈ Set.Icc (0:ℝ) 1 := by
  unfold gate flag
  split_ifs <;> norm_num

omit [NeZero L] in
theorem numerator_full (α B w : ℝ) (d : Momentum → ℝ) :
    Duet.Full 𝑺 (numerator α B w d) := by
  constructor <;> intro p q <;> simp only [numerator]
  · rw [(full 𝑺 _).1 p q,show 𝑺-q-p = 𝑺-p-q by abel,gate_comm α B w q p]
    ring
  rw [(full 𝑺 _).2 p q,show 𝑺-(𝑺-p-q)-q = p by abel,gate_comm α B w q p,
    gate_comm α B w (𝑺-p-q) p,gate_comm α B w (𝑺-p-q) q]
  ring

omit [NeZero L] in
theorem symmetric (α B w : ℝ) (d : Momentum → ℝ) : Duet.Full 𝑺 (kernel α B w d) := by
  constructor <;> intro p q <;> rw [kernel,kernel]
  · rw [(numerator_full α B w d).1 p q,(full 𝑺 _).1 p q]
  rw [(numerator_full α B w d).2 p q,(full 𝑺 _).2 p q]

omit [NeZero L] in
theorem reference_eq (α B w : ℝ) (d : Momentum → ℝ) (p q : Site L) :
    reference α B w d p q = w/𝑽^2 * (legs 𝑺 (source α B w d) p q /
      legs 𝑺 (TripleSquare.dispersion (Tiles.mass w)) p q) := by
  unfold reference TripleSquare.dual legs Plume.force
  simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow]
  ring

end Barb
end Moat
