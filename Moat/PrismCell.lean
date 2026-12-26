module

public import Moat.PrismArc

/-! # A square-integrable cap on the two arcs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Prism

open Moat.Chords Moat.Side Moat.Window Moat.Spectral Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {k l q P : Site L} {t σ d u v D p : ℝ}
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R B : Finset (Site L)}
    {a b e r h : ℝ}
local notation "𝑉" => volume L

def arcs (t p : ℝ) (P : Site L) :=
  cell L (center P) (4*p^2) (3*t) ∪ cell L (-center P) (4*p^2) (3*t)

def bar (d t p : ℝ) (P l : Site L) : ℝ :=
  if l ∈ arcs t p P then 10^11 * cap d t else 10^11 * p * cap d t

theorem arcs_card (ht : 0 < t) (ht' : 3*t ≤ 1/100) (hL : 1 ≤ t*L)
    (hp : t ≤ p^2) (P : Site L) :
    ((arcs t p P).card : ℝ) ≤ 576*p^2*t*𝑉 := by
  have hl : 1 ≤ 3*t*L := by linarith
  apply (Nat.cast_le.mpr (card_union_le _ _)).trans
  rw [Nat.cast_add]
  linarith only [cell_card (center P) (by positivity : 0 < 3*t) ht' hl
    (by linarith : 3*t ≤ 4*p^2),cell_card (-center P) (by positivity : 0 < 3*t)
      ht' hl (by linarith : 3*t ≤ 4*p^2)]

theorem bars (ht : 0 < t) (ht' : 3*t ≤ 1/100) (hL : 1 ≤ t*L)
    (hp : t ≤ p^2) (P : Site L) (d : ℝ) :
    ∑ l ∈ shell L (3*t), bar d t p P l ^2 ≤
      (10^13 * p * cap d t)^2 * (t*𝑉) := by
  have hh (l : Site L) : bar d t p P l ^2 ≤
      (if l ∈ arcs t p P then (10^11*cap d t)^2 else 0) + (10^11*p*cap d t)^2 := by
    unfold bar
    split
    · exact le_add_of_nonneg_right (sq_nonneg _)
    simp
  refine (sum_le_sum fun l _ => hh l).trans ?_
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have hs := (Nat.cast_le.mpr (card_le_card
    (show (shell L (3*t)).filter (· ∈ arcs t p P) ⊆ arcs t p P from fun _ h => (mem_filter.mp h).2))).trans
      (arcs_card ht ht' hL hp P)
  have hm := shell_card (by positivity : 0 ≤ 3*t) (by linarith : 1 ≤ 3*t*L)
  refine (add_le_add (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hm (sq_nonneg _))).trans ?_
  have hv := volume_pos L
  linarith only [show 0 ≤ p^2*cap d t^2*t*𝑉 by positivity]

end Prism
end Moat
