module

public import Moat.AvensAverage

/-! # The axis transfer cost summed over all positions and frequency cells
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


def mix (P : 𝑲 → Bool × J → X → ℂ) (o : Bool) (w : 𝑲 → 𝑿) :=
  ∑ x, mixCost (branch (P x) o) (branch (P x) (!o)) (w x)

def slack (P : 𝑲 → Bool × J → X → ℂ) (ha : 0 < a) (v : 𝑲 → 𝑿) :=
  ∑ x, Olive.slack (P x) ha (v x)

def gapSum (P : 𝑲 → Bool × J → X → ℂ) (v w : 𝑲 → 𝑿) :=
  ∑ x, ‖v x - (2:ℂ) • LocalTest.occ (P x) (w x)‖^2

def funds (P : 𝑲 → Bool × J → X → ℂ) (a : ℝ) (v : 𝑲 → 𝑿) :=
  ∑ x, Valve.charge (P x) a (v x)

theorem result (hz : Frame r Z) (hp : ∀ x, Parallel (P x)) (hq : ∀ x, Parallel (Q x))
    (h : ∀ x y, Apart (P x) (Q y)) (hm : ∀ x, Match (P x) (Q x) (v x))
    (ha : 0 < a) (he : 0 < e)
    (ht : ∀ x, Guard.trace (P x) + Guard.trace (Q x) ≤ e^2*a)
    (o : Bool) (w : 𝑲 → 𝑿) :
    a * error Z P Q ha o v ≤
      512*a*mix P o w + 224*slack P ha v + 168*a*gapSum P v w +
      64*e*funds P a v + 16*a*variation Z v +
      32*a*variation Z (fun x => LocalTest.occ (branch (P x) o) (w x)) := by
  let u := fun x => LocalTest.occ (branch (P x) o) (w x)
  have h₁ := average hz hp h ha o v u
  have h₂ := sum_le_sum (s:=univ) fun x _ =>
    Mimosa.result (hp x) (hq x) (h x x) (hm x) he ha (ht x) o (w x)
  have h₃ := sum_le_sum (s:=univ) fun x _ =>
    Mimosa.near (hp x) ha o (v x) (w x)
  have h₄ := sum_le_sum (s:=univ) fun x _ =>
    show a*‖Sorrel.offset (P x) ha (v x)‖^2 ≤ Olive.slack (P x) ha (v x) from
      le_add_of_nonneg_right (mass_nonneg ..)
  simp only [sum_add_distrib,←mul_sum] at h₂ h₃ h₄
  unfold mix slack gapSum funds
  dsimp only [u] at h₁
  linarith only [mul_le_mul_of_nonneg_left h₁ ha.le,h₂,mul_le_mul_of_nonneg_left h₃ ha.le,h₄]

end Avens
end Moat
