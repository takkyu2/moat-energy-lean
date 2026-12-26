module

public import Moat.SageBand
public import Moat.DuneExact

/-! # Absolute error of the signed difference in one chart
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

variable (h : Both x L (p^6) (1/p) w e u D P j)
include h

local notation "𝒩" => (numerator w d j P - numerator w 0 j P)
local notation "𝒯" => (𝒎 (d D) - 𝒎 0)

theorem fraction (hL : 4 ∣ L) (hd : Tame C d) (hc : 4*C ≤ 1/x)
    (hj : 𝑫 j ≠ 0 ∨ d D ≠ 0) :
    |𝒩/𝑨| ≤ 2/x^5 ∧ |𝒩/𝑨 - 𝒯/a₀ D 𝑸 u.2| ≤ 4*x^19 := by
  have hx := h.pos
  have hy := zero_lt_one.trans_le hd.one
  have ht := hd.mono (show C ≤ 1/x by linarith only [hc,hy])
  obtain ⟨ha,hb⟩ := floors h hL hd hc hj
  constructor
  · rw [abs_div,abs_of_pos ((sq_pos_of_pos hx).trans_le ha)]
    exact (div_le_div₀ (by positivity) (magnitude h ht) (by positivity) ha).trans_eq (by
      field_simp)
  refine (Gauge.fraction (pow_pos hx 2) ha hb _ _).trans ?_
  refine (add_le_add (div_le_div_of_nonneg_right (numerator_diff h ht) (sq_nonneg _))
    (div_le_div_of_nonneg_right (mul_le_mul (magnitude h ht) (Dune.shift_den h hL)
      (abs_nonneg _) (by positivity)) (sq_nonneg _))).trans ?_
  rw [show 2*x^24/x^2=2*x^22 by field_simp,show 2/x^3*x^26/(x^2)^2=2*x^19 by field_simp]
  linarith only [h.mono (i:=19) (j:=22)]

theorem ratio (hL : 4 ∣ L) (hd : Tame C d) (hc : 4*C ≤ 1/x) :
    |J (arc e u.1)/J (point e w u)*(𝒩/𝑨) - 𝒯/a₀ D 𝑸 u.2| ≤ x^18 := by
  have hx := h.pos
  by_cases hj : 𝑫 j ≠ 0 ∨ d D ≠ 0
  · let R := J (arc e u.1)/J (point e w u)
    let M := 𝒩/𝑨
    let F := 𝒯/a₀ D 𝑸 u.2
    obtain ⟨hb,hd'⟩ := fraction h hL hd hc hj
    have hh : |(R-1)*M| ≤ x^19 := by
      rw [abs_mul]
      refine (mul_le_mul h.ratio hb (abs_nonneg _) (by positivity)).trans ?_
      rw [show x^390*(2/x^5)=2*x^385 by field_simp]
      exact h.drop
    change |R*M-F| ≤ _
    rw [show R*M-F = (R-1)*M+(M-F) by ring]
    refine (abs_add_le ..).trans ?_
    linarith only [hh,hd',h.drop (i:=18) (j:=19) (C:=5)]
  push Not at hj
  have hz := hj.1
  rw [Offset.endpoint] at hz
  simp [numerator,hz,hj.2]
  positivity

end Sage
end Moat
