module

public import Moat.OffsetCycles
public import Moat.OffsetRecombine

/-! # Exact equality with the full trimer dual square and its angular mass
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

open Gauge TripleSquare

def endpointAt (w : ℝ) (d : Momentum → ℝ) (P : Site L) := endpoint w d (P-𝑺)
def source (α B w : ℝ) (d : Momentum → ℝ) : Site L → ℝ :=
  zed α B w + endpointAt w d
def cost3 (L : ℕ) [NeZero L] (α B w : ℝ) (d : Momentum → ℝ) :=
  dualCost (Duet.tip L) (TripleSquare.dispersion (Tiles.mass w)) (source α B w d) / (w*(Moat.volume L)^2)

theorem disjoint (hL : 4 ∣ L) (h : Scale x L α B w) (hd : Tame (1/x) d) (P : Site L) :
    zed α B w P * endpointAt w d P = 0 := by
  by_cases hp : endpointAt w d P = 0
  · rw [hp,mul_zero]
  have he := end_disjoint (j:=P-𝑺) hL h hd hp
  rw [add_sub_cancel] at he
  rw [zed_zero he,zero_mul]

def diagTerm (α B w : ℝ) (P K : Site L) :=
  zed α B w P ^ 2 / legs 𝑺 (TripleSquare.dispersion (Tiles.mass w)) P K

def addTerm (α B w : ℝ) (d : Momentum → ℝ) (P K : Site L) :=
  (mix (zed α B w P) (zed α B w K) (endpointAt w d (𝑺-P-K)) +
    2*endpointAt w d P * endpointAt w d (𝑺-P-K)) /
      legs 𝑺 (TripleSquare.dispersion (Tiles.mass w)) P K

theorem diagTotal (α B w : ℝ) (P : Site L) :
    ∑ K, diagTerm α B w P K = 𝑽 * (zed α B w P ^ 2 * Gauge.row w P) := by
  have hh (K : Site L) : diagTerm α B w P K =
      zed α B w P ^ 2 * (1/legs 𝑺 (TripleSquare.dispersion (Tiles.mass w)) K P) := by
    rw [diagTerm,legs,legs,add_comm (TripleSquare.dispersion _ P),show 𝑺-P-K = 𝑺-K-P by abel,mul_one_div]
  simp_rw [hh]
  rw [←mul_sum,Gauge.row,TripleSquare.resolvent]
  have hv := volume_pos L
  field_simp

omit [NeZero L] in
theorem addTotal (hw : 0 < w) (α B : ℝ) (d : Momentum → ℝ) (j P : Site L) :
    addTerm α B w d P (other P j) =
      (cross α B w d j P + overlap w d j P)/w^2 := by
  rw [addTerm,show 𝑺-P-other P j = 𝑺+j by unfold other;abel,
    energy_eq hw,endpointAt,endpointAt,add_sub_cancel_left,cross,overlap,←add_div,
    div_div,mul_comm (energy w j P),mul_right_comm (2:ℝ) (endpoint w d j)]

theorem total (hL : 4 ∣ L) (h : Scale x L α B w) (hd : Tame (1/x) d) :
    cost3 L α B w d = diagonal L α B w +
      (avg w (cross (L:=L) α B w d) + avg w (overlap (L:=L) w d))/2 := by
  have he (P K : Site L) : orbit (zed α B w) (endpointAt w d)
      (TripleSquare.dispersion (Tiles.mass w)) P K (𝑺-P-K) =
      diagTerm α B w P K + addTerm α B w d P K := by
    rw [orbit,diagTerm,addTerm,←add_div]
    rfl
  have hh (P : Site L) :
      ∑ K, addTerm α B w d P K = ∑ j, (cross α B w d j P + overlap w d j P)/w^2 := by
    rw [←other_sum P (addTerm α B w d P)]
    exact sum_congr rfl fun j _ => addTotal h.width α B d j P
  rw [cost3,source,disjoint_cost _ _ _ (disjoint hL h hd)]
  simp_rw [he,sum_add_distrib,diagTotal,hh,←sum_div,sum_add_distrib]
  rw [←mul_sum,sum_comm (f:=fun (P j : Site L) => cross α B w d j P),
    sum_comm (f:=fun (P j : Site L) => overlap w d j P),Gauge.diagonal,normAvg,avg,avg]
  have hw := h.width
  have hv := volume_pos L
  field_simp

end Offset
end Moat
