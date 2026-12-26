module

public import Moat.BarbPrice
public import Moat.BarbRepair

/-! # The complete price of projecting the carrier marginal out of the trial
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

local notation "𝑭" => Feather.row w (Feather.entry x α B w d)
local notation "𝑬" => Feather.error L x α B w d
local notation "𝑲" => kernel α B w d
local notation "𝑹" => reference α B w d
variable {β Z : ℝ}

theorem join (Q : Site L) (f : Site L → ℝ) (hf : ∀ p, 0 ≤ f p) (T U : Duet.Kernel L) :
    TripleSquare.weight Q f (T-U) ≤
      2*(TripleSquare.weight Q f T + TripleSquare.weight Q f U) := by
  simp only [TripleSquare.weight,Pi.sub_apply,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun q _ => sum_le_sum fun p _ => ?_
  have hh : 0 ≤ legs Q f p q := add_nonneg (add_nonneg (hf _) (hf _)) (hf _)
  have he := mul_nonneg (mul_nonneg (sq_nonneg 𝑽) hh) (sq_nonneg (T p q+U p q))
  linarith only [he]

theorem included (w : ℝ) (T : Duet.Kernel L) :
    TripleSquare.weight 𝑺 (TripleSquare.dispersion (Tiles.mass w)) T ≤
      TripleSquare.weight 𝑺 (Loom.tariff w) T := by
  rw [show Loom.tariff (L:=L) w = TripleSquare.dispersion (Tiles.mass w) +
    (fun _ => w^2) from rfl,TripleSquare.split]
  exact le_add_of_nonneg_right (TripleSquare.positive _ (fun _ => sq_nonneg _) _)

theorem gap (h : Scale x L α B w) (hs : Loom.Space L w β Z)
    (hd : Tame C d) (hc : C ≤ 1/x) :
    TripleSquare.weight 𝑺 𝑫 (prepared x α B w β Z d - 𝑹) ≤
      (221184*C^6*wasteBound α B + 270*Z^8*𝑬)*w^3 := by
  rw [prepared,sub_right_comm]
  refine (join _ _ (dispersion_nonneg (Plume.positive _)) _ _).trans ?_
  have he := hs.tariff 𝑭
  rw [Loom.norm_eq h.width] at he
  exact (mul_le_mul_of_nonneg_left (add_le_add (estimate hs.box h hd hc)
    ((included _ _).trans he)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by rw [Feather.error]; ring)

def budget (L : ℕ) [NeZero L] (x α B w : ℝ) (d : Momentum → ℝ) (β Z : ℝ) :=
  let T : Duet.Kernel L := prepared x α B w β Z d
  TripleSquare.weight (Duet.tip L) (TripleSquare.dispersion (Tiles.mass w)) (T-reference α B w d)
    + Duet.first (Duet.marginal T - outside x α B w d)

theorem bound (h : Scale x L α B w) (hs : Loom.Space L w β Z)
    (hd : Tame C d) (hc : C ≤ 1/x) :
    budget L x α B w d β Z ≤
      (221184*C^6*wasteBound α B + (270*Z^8+737280*Z^6)*𝑬)*w^3 :=
  (add_le_add (gap h hs hd hc) (remainder h hs (hd.mono hc))).trans_eq (by ring)

end Barb
end Moat
