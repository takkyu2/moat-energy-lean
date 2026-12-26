module

public import Moat.PollenResult

/-! # Low trimer projection and the exact kinetic control of its tail
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace SplitLeg
open Contour Chords Bristle
open Offset hiding value
variable {L : ℕ} [NeZero L] {Q i j p q k l : Site L} {H a w t r ρ : ℝ}
    {T U : Duet.Kernel L} {f : Site L → ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
local notation "𝕄" => TripleSquare.weight Q (Tiles.mass w)
set_option exponentiation.threshold 5000
def low (Q : Site L) (H : ℝ) (p q : Site L) : Prop :=
  height p ≤ H ∧ height q ≤ H ∧ height (Q-p-q) ≤ H

def cut (Q : Site L) (H : ℝ) (T : Duet.Kernel L) (p q : Site L) :=
  if low Q H p q then T p q else 0

omit [NeZero L] in
theorem cut_live (h : cut Q H T p q ≠ 0) : low Q H p q ∧ T p q ≠ 0 := by
  by_cases hs : low Q H p q
  · exact ⟨hs,by rwa [cut,ite_eq_left hs] at h⟩
  exact False.elim (h (ite_eq_right hs))

omit [NeZero L] in
theorem full (h : Duet.Full Q T) : Duet.Full Q (cut Q H T) := by
  constructor
  · intro p q
    have he : low Q H p q ↔ low Q H q p := by
      rw [low,low,show Q-p-q = Q-q-p by abel];tauto
    rw [cut,cut,he,h.1 p q]
  intro p q
  have he : low Q H p q ↔ low Q H (Q-p-q) q := by
    rw [low,low,show Q-(Q-p-q)-q = p by abel];tauto
  rw [cut,cut,he,h.2 p q]

omit [NeZero L] in
theorem cut_sq (Q : Site L) (H : ℝ) (T : Duet.Kernel L) (p q : Site L) :
    cut Q H T p q^2 ≤ T p q^2 := by
  rw [cut]; split
  · exact le_rfl
  simp only [zero_pow (by decide : 2 ≠ 0),sq_nonneg]

theorem size (Q : Site L) (H : ℝ) (T : Duet.Kernel L) :
    Duet.second (cut Q H T) ≤ Duet.second T :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => sum_le_sum fun p _ => cut_sq Q H T p q)
    (sq_nonneg _)

theorem mass (Q : Site L) (H w : ℝ) (T : Duet.Kernel L) :
    TripleSquare.weight Q (Tiles.mass w) (cut Q H T) ≤ TripleSquare.weight Q (Tiles.mass w) T :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_left (cut_sq Q H T p q) (show 0 ≤ TripleSquare.legs Q (Tiles.mass w) p q from
      add_nonneg (add_nonneg (Plume.positive ..) (Plume.positive ..)) (Plume.positive ..)))
    (by positivity)

end SplitLeg
end Moat
