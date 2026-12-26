module

public import Moat.SageSymm
public import Moat.SageChart
public import Moat.SageFraction

/-! # Two-sided chart comparison for the endpoint correction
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
local notation "𝒅" => d D
local notation "𝒎" => Offset.mix (Z 𝑸 (Prod.snd u)) (Z 𝑸 (moved D 𝑸 (Prod.snd u)))
set_option maxHeartbeats 500000

theorem clipped (h : Both x L (p^6) (1/p) w e u D P j) (hL : 4 ∣ L)
    (hd : Tame C d) (hc : 4*C ≤ 1/x) :
    |sheet e w (pair (L:=L) x p w d) (D,u) - chart d e (D,u)| ≤ x^18 := by
  rw [sheet_value h.offset,h.value,pair,
    ite_eq_left (show region x (p^6) (1/p) w P j from ⟨h.support,h.retained,h.localize⟩),
    chart_eq,mul_assoc,←mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (density_bound h.base)).trans
    (Sage.ratio h hL hd hc)

theorem matches_pair (hL : 4 ∣ L) (h : 𝑯) (hd : Tame C d) (hc : 4*C ≤ 1/x) :
    matchesOn x (p^6) (1/p) w (pair (L:=L) x p w d) (chart d) := by
  rintro e ⟨D,u⟩ hz
  by_cases hh : ∃ j P, Both x L (p^6) (1/p) w e u D P j
  · obtain ⟨j,P,hP⟩ := hh
    exact Or.inl ⟨hP.window,clipped hP hL hd hc⟩
  refine Or.inr ⟨fun hi => hh (inner_both h e hz hi),?_⟩
  by_contra hn
  obtain ⟨j,P,hj,hP,hN⟩ := sheet_hit h hz (fun _ _ hn => (Sage.active hn).1) hn
  exact hh ⟨j,P,⟨hP,hj,(Sage.active hN).2.2⟩,(Sage.active hN).2.1⟩

theorem near (hL : 4 ∣ L) (h : 𝑯) (hd : Profile d) (ht : Tame C d) (hc : 4*C ≤ 1/x) :
    |Offset.avg w (Sage.localTerm (L:=L) x p w d) -
      2*(Transfer.charge d 0-Transfer.charge 0 0)| ≤
      Offset.error x (p^6) (1/p) (chart d) := by
  rw [Sage.symm,←Sage.integral hd]
  exact Offset.compare h (fun _ _ hn => (Sage.active hn).1) (matches_pair hL h ht hc)
    (test hd)

end Sage
end Moat
