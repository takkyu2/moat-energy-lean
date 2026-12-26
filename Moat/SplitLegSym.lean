module

public import Moat.PollenSupport

/-! # Reindexing a three-leg sum around a distinguished leg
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
omit [NeZero L] in
theorem flip (ht : Duet.Full Q T) (p q : Site L) :
    T p q = T p (Q-p-q) := by
  rw [ht.1 p q,ht.2 q p,ht.1 (Q-q-p) p,show Q-q-p = Q-p-q by abel]

omit [NeZero L] in
theorem rotate (ht : Duet.Full Q T) (p q : Site L) :
    T p q = T (Q-p-q) p := (flip ht p q).trans (ht.1 ..)

theorem flip_sum (Q : Site L) (T : Duet.Kernel L) :
    (∑ q, ∑ p, T p (Q-p-q)) = ∑ q, ∑ p, T p q := by
  rw [sum_comm,sum_comm (f:=fun q p => T p q)]
  exact sum_congr rfl fun p _ => Fintype.sum_equiv (Equiv.subLeft (Q-p)) _ _ fun q => rfl

theorem trade_sum (Q : Site L) (T : Duet.Kernel L) :
    (∑ q, ∑ p, T (Q-p-q) q) = ∑ q, ∑ p, T p q := by
  refine sum_congr rfl fun q _ => Fintype.sum_equiv (Equiv.subLeft (Q-q)) _ _ fun p => ?_
  change T _ q = T (Q-q-p) q
  rw [show Q-p-q = Q-q-p by abel]

end SplitLeg
end Moat
