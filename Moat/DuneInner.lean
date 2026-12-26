module

public import Moat.DuneFraction

/-! # One-sided exchange estimate on each active cell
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

def inside (x p w : ℝ) (j P : Site L) :=
  if Loam.cut p w P ∧ Loam.cut p w (other P j) ∧ closeToTip x w j then
    2*Offset.value w P*Offset.value w (other P j)/Cove.denom w j P else 0

omit [NeZero L] in
theorem active (h : inside x p w j P ≠ 0) :
    𝑶 P ∧ 𝑶 𝒖 ∧ closeToTip x w j :=
  by_contra fun hh => h (ite_eq_right hh)

theorem clipped (h : Both x L (p^6) (1/p) w e u D P j) (hL : 4 ∣ L)
    (hp : 𝑶 P) (hk : 𝑶 𝒖) :
    |sheet e w (inside (L:=L) x p w) (D,u) - Transfer.rawChart 0 0 e (D,u)| ≤ x^18 := by
  have hx := h.pos
  let R := J (arc e u.1)/J (point e w u)
  let M := 𝒁/𝑨
  let F := bare D 𝑸 u.2
  have hh : |(R-1)*M| ≤ x^20 := by
    rw [abs_mul]
    refine (mul_le_mul h.ratio (cost_bound h hp) (abs_nonneg _) (by positivity)).trans ?_
    rw [show x^390*(2/x^2)=2*x^388 by field_simp]
    exact h.drop
  rw [sheet_value h.offset,h.value,inside,ite_eq_left ⟨hp,hk,h.localize⟩,
    bare_eq,mul_assoc,←mul_sub,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (density_bound h.base)).trans ?_
  change |R*M-F| ≤ _
  rw [show R*M-F = (R-1)*M+(M-F) by ring]
  refine (abs_add_le ..).trans ?_
  exact (add_le_add hh (cost_change h hL hp)).trans
    (by rw [←two_mul];exact h.drop)

end Dune
end Moat
