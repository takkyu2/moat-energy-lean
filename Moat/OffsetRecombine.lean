module

public import Moat.OffsetOverlap

/-! # Exact separation of the exchange into interior, remote, and endpoint tails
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

open Gauge

def cross (α B w : ℝ) (d : Momentum → ℝ) (j P : Site L) :=
  mix (zed α B w P) (zed α B w (other P j)) (endpoint w d j) / energy w j P

omit [NeZero L] in
theorem zed_zero (hp : ¬Far α B w P) : zed α B w P = 0 := ite_eq_right hp
omit [NeZero L] in
theorem zed_value (hp : Far α B w P) : zed α B w P = value w P := ite_eq_left hp

omit [NeZero L] in
theorem cross_split (h : Scale x L α B w) (hd : Tame (1/x) d) (j P : Site L) :
    cross α B w d j P =
      localTerm x α B w d j P + remote x α B w j P + shortfall α B w d j P := by
  rw [cross,localTerm,remote,shortfall,region]
  by_cases hp : Far α B w P
  · by_cases ho : Far α B w (other P j)
    · by_cases hj : closeToTip x w j
      · simp only [hp,ho,hj,zed_value hp,zed_value ho,numerator,endpoint]
        simp
      · have he : endpoint w d j = 0 := by_contra fun hh => hj (end_local h hd hh)
        simp [hp,ho,hj,zed_value hp,zed_value ho,he,mix]
        ring
    simp [ho,zed_zero ho,mix]
    ring
  simp [hp,zed_zero hp,mix]
  ring

theorem sum_avg (w : ℝ) (W F : Site L → Site L → ℝ) :
    avg w (fun j P => W j P + F j P) = avg w W + avg w F := by
  unfold avg
  simp only [sum_add_distrib,add_div]

theorem recombine (h : Scale x L α B w) (hd : Tame (1/x) d) :
    avg w (cross (L:=L) α B w d) =
      avg w (localTerm (L:=L) x α B w d) + avg w (remote (L:=L) x α B w) +
      avg w (shortfall (L:=L) α B w d) := by
  rw [show cross (L:=L) α B w d = fun j P => localTerm x α B w d j P +
    remote x α B w j P + shortfall α B w d j P from funext fun j => funext (cross_split h hd j),
    sum_avg,sum_avg]

end Offset
end Moat
