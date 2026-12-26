module

public import Moat.DuneExact
public import Moat.DuneBand
public import Moat.DuneOuter

/-! # Approximation of the bare exchange on retained cells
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

theorem mix_zero (a b : ℝ) : Offset.mix a b 0 = 2*a*b := by
  rw [Offset.mix];ring

variable (h : Both x L (p^6) (1/p) w e u D P j)
include h

theorem small_num :
    |𝒁 - 2*Z 𝑸 u.2*Z 𝑸 (moved D 𝑸 u.2)| ≤ x^24 := by
  have hx := h.pos
  have ht : Offset.Tame (1/x) 0 := by
    refine ⟨(one_le_div hx).mpr (by simpa using h.cap 1),?_,?_,?_,?_⟩
    · intro v; simp only [Pi.zero_apply,abs_zero];positivity
    · intro v l; simp only [Pi.zero_apply,sub_zero,abs_zero];positivity
    · simp
    · simp
  simpa only [Offset.numerator,Pi.zero_apply,mix_zero] using h.num_diff ht

theorem cost_change (hL : 4 ∣ L) (hp : 𝑶 P) :
    |𝒁/𝑨 - bare D 𝑸 u.2| ≤ x^20 := by
  have hx := h.pos
  obtain ⟨ha,hb⟩ := floors h hp
  unfold bare
  refine (Gauge.fraction (pow_pos hx 2) ha hb _ _).trans ?_
  refine (add_le_add (div_le_div_of_nonneg_right (small_num h) (sq_nonneg _))
    (div_le_div_of_nonneg_right (mul_le_mul (value_sq h.alpha h.support h.retained)
      (shift_den h hL) (abs_nonneg _) (by norm_num)) (sq_nonneg _))).trans ?_
  rw [show x^24/x^2=x^22 by field_simp,show 2*x^26/(x^2)^2=2*x^22 by field_simp]
  linarith only [h.drop (i:=20) (j:=22) (C:=3)]

theorem cost_bound (hp : 𝑶 P) : |𝒁/𝑨| ≤ 2/x^2 := by
  have hx := h.pos
  have ha := (floors h hp).1
  rw [abs_div,abs_of_pos ((sq_pos_of_pos hx).trans_le ha)]
  exact div_le_div₀ (by norm_num) (value_sq h.alpha h.support h.retained) (by positivity) ha

end Dune
end Moat
