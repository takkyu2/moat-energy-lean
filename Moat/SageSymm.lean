module

public import Moat.SageLocal
public import Moat.OffsetMixed
public import Moat.DuneFraction

/-! # Symmetrizing the linear term over the two common momenta
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Sage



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

variable {l k : Site L} {C t₀ δ τ p : ℝ}
local notation "𝑺" => Duet.tip L

open Moat.Offset
local notation "𝑶" => Loam.cut p w
local notation "𝒖" => other P j
local notation "𝑯" => Scale x L (p^6) (1/p) w

local notation "𝑸" => arc e (Prod.fst u)
local notation "𝒁" => 2*Offset.value w P*Offset.value w (other P j)
local notation "𝑨" => Cove.denom w j P
local notation "𝒚" => (D,u)


local notation "𝑫" => Offset.endpoint w d
local notation "𝑭" => Far (p^6) (1/p) w
set_option maxHeartbeats 500000

def pair (x p w : ℝ) (d : Momentum → ℝ) (j P : Site L) :=
  if region x (p^6) (1/p) w P j then
    (numerator w d j P - numerator w 0 j P)/Cove.denom w j P else 0

omit [NeZero L] in
theorem reflected (x p w : ℝ) (d : Momentum → ℝ) (j P : Site L) :
    Sage.localTerm x p w d j P + Sage.localTerm x p w d j (other P j) =
      2*pair x p w d j P := by
  have ho : other (other P j) j = P := by unfold other; abel
  have hr : region x (p^6) (1/p) w (other P j) j ↔ region x (p^6) (1/p) w P j := by
    rw [region,region,ho,and_left_comm]
  rw [Sage.localTerm,Sage.localTerm,pair]
  by_cases hh : region x (p^6) (1/p) w P j
  · rw [ite_eq_left hh,ite_eq_left (hr.mpr hh),ite_eq_left hh]
    simp only [Cove.denom,ho,numerator,Pi.zero_apply,Offset.endpoint,Sage.change,Offset.mix,
      add_comm (radialIndex w (other P j)^2) (radialIndex w P^2)]
    ring
  rw [ite_eq_right hh,ite_eq_right (mt hr.mp hh),ite_eq_right hh,add_zero,mul_zero]

theorem symm (x p w : ℝ) (d : Momentum → ℝ) :
    Offset.avg w (Sage.localTerm (L:=L) x p w d) = Offset.avg w (pair (L:=L) x p w d) := by
  rw [Offset.avg,Offset.avg]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have he := sum_congr (s₁:=univ) rfl (fun P _ => reflected x p w d j P)
  rw [sum_add_distrib,rotated_sum,←mul_sum] at he
  linarith only [he]

omit [NeZero L] in
theorem active (hn : pair x p w d j P ≠ 0) : region x (p^6) (1/p) w P j := by
  by_contra hh
  exact hn (ite_eq_right hh)

end Sage
end Moat
