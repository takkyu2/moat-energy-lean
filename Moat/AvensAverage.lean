module

public import Moat.AvensPoint
public import Moat.AvensVariation

/-! # No loss proportional to the number of cells when moving the gate
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Avens
open Moat.Chords Moat.Spectral Moat.Pane Moat.Axial Moat.Sieve
variable {L : ℕ} [NeZero L] {x y z k m : Site L} {a b d e r s : ℝ}
    {Z W : Finset (Site L)} {σ : Site L → ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "𝑲" => Site L
local notation "𝒲" => Axial.window
set_option maxHeartbeats 900000

open Moat.LocalTest Moat.Mimosa
variable {X J : Type} [Fintype X] [Fintype J]
    {P Q : Site L → Bool × J → X → ℂ} {o : Bool} {ha : 0 < a}
local notation "𝑿" => Wave X
set_option maxHeartbeats 1400000

open Moat.Valve
variable {B C : Bool × J → X → ℂ}
variable {v w : Site L → Wave X}


def error (Z : Finset 𝑲) (P Q : 𝑲 → Bool × J → X → ℂ) (ha : 0 < a)
    (o : Bool) (v : 𝑲 → 𝑿) :=
  ∑ x, ∑ m, ∑ j,
    ‖residual (P x) ha o (cell Z (read Q ha o v) x m j)‖^2

theorem from_left (hz : Frame r Z) (f : 𝑲 → ℝ) :
    ∑ x, ∑ y, 𝒲 Z x y*f x = ∑ x, f x := by
  simp only [←sum_mul,(Axial.kernel hz).row,one_mul]

theorem from_right (hz : Frame r Z) (f : 𝑲 → ℝ) :
    ∑ x, ∑ y, 𝒲 Z x y*f y = ∑ y, f y := by
  rw [sum_comm]
  simp only [←sum_mul,(Axial.kernel hz).column,one_mul]

theorem average (hz : Frame r Z) (hp : ∀ x, Parallel (P x))
    (h : ∀ x y, Apart (P x) (Q y)) (ha : 0 < a) (o : Bool) (v u : 𝑲 → 𝑿) :
    error Z P Q ha o v ≤
      2*(∑ y, ∑ j, ‖arm (Q y) ha (o,j) (v y-(2:ℂ) • u y)‖^2) +
      16*variation Z v + 32*(∑ x, ‖Mimosa.focus (P x) ha o (v x)-u x‖^2) +
      32*variation Z u := by
  have he := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ =>
    mul_le_mul_of_nonneg_left (point (hp x) (h x y) ha o (v y) (v x) (u y) (u x))
      ((Axial.kernel hz).pos x y)
  simp only [error,localize,read]
  refine he.trans_eq ?_
  simp only [mul_add,mul_left_comm (𝒲 Z _ _) (2:ℝ),mul_left_comm (𝒲 Z _ _) (16:ℝ),
    mul_left_comm (𝒲 Z _ _) (32:ℝ),sum_add_distrib,←mul_sum,variation,
    from_left hz,from_right hz]

end Avens
end Moat
