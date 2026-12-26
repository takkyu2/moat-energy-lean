module

public import Moat.DuneInner

/-! # The exchange on the inner charts is bounded by the charge at zero
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Dune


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

theorem one_chart (hL : 4 ∣ L) (h : 𝑯) (e : Arc) :
    (∫ U, sheet e w (inside (L:=L) x p w) U ∂fullMeasure) ≤
      (∫ U, Transfer.rawChart 0 0 e U ∂fullMeasure) + 64*x^3 := by
  obtain ⟨ha,he⟩ := allowance_test h.pos
  have hi := Transfer.zero_integrable zero_profile e
  rw [←he,←integral_add hi ha]
  refine integral_mono_ae (sheet_test e h.width _).1 (hi.add ha) ?_
  filter_upwards [Transfer.interior] with U hu
  obtain ⟨D,u⟩ := U
  by_cases hn : sheet e w (inside (L:=L) x p w) (D,u) = 0
  · rw [hn,allowance]
    exact add_nonneg (positive hu e D) (Set.indicator_nonneg
      (fun _ _ => pow_nonneg h.pos.le 18) _)
  obtain ⟨j,P,hj,hP,hN⟩ := sheet_hit h hu (fun _ _ hn => (active hn).1.1) hn
  obtain ⟨hp,hk,hc⟩ := active hN
  have hh : Both x L (p^6) (1/p) w e u D P j := ⟨⟨hP,hj,hc⟩,hk.1⟩
  rw [allowance,Set.indicator_of_mem hh.window,add_comm]
  exact sub_le_iff_le_add.mp (le_of_abs_le (clipped hh hL hp hk))

def defect (x : ℝ) := (∑ _ : Arc, 64*x^3)/(2*π)^2 + 10^56*x

theorem result (hL : 4 ∣ L) (h : 𝑯) :
    avg w (Cove.fixed (L:=L) p w) ≤ 2*Transfer.charge 0 0 + defect x := by
  have h₁ : avg w (Cove.fixed (L:=L) p w) =
      avg w (inside (L:=L) x p w) + avg w (outside (L:=L) x p w) := by
    rw [avg,avg,avg,←add_div,←sum_add_distrib]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [←sum_add_distrib]
    refine sum_congr rfl fun P _ => ?_
    by_cases hj : closeToTip x w j <;> simp [Cove.fixed,inside,outside,hj]
  rw [h₁,defect,← add_assoc]
  refine add_le_add ?_ (le_of_abs_le (exchange_remote hL h))
  rw [double_sum h (fun _ _ hn => (active hn).1.1)]
  refine (div_le_div_of_nonneg_right (sum_le_sum (fun e _ => one_chart hL h e))
    (sq_nonneg (2*π))).trans_eq ?_
  rw [sum_add_distrib, Transfer.charge];ring

theorem defect_zero {ι : Type*} {l : Filter ι} {z : ι → ℝ} (hx : Tendsto z l (𝓝 0)) :
    Tendsto (fun i => defect (z i)) l (𝓝 0) := by
  have hh := ((tendsto_finsetSum (univ : Finset Arc) fun _ _ =>
    (hx.pow 3).const_mul 64).div_const ((2*π)^2)).add (hx.const_mul (10^56))
  simpa [defect] using hh

end Dune
end Moat
