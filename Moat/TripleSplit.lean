module

public import Moat.TripleDual

/-! # Separating the pair resolvent and the exchanged row, with exact multiplicities
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace TripleSquare
open Moat.Duet
variable {L : ℕ} [NeZero L] {Q p q : Site L} {f d y z : Site L → ℝ}
    {t v u : ℝ} {U T : Kernel L}
local notation "𝑽" => volume L
def resolvent (Q : Site L) (d : Site L → ℝ) (q : Site L) :=
  (∑ p, 1/legs Q d p q)/𝑽

def exchange (Q : Site L) (d y : Site L → ℝ) (q : Site L) :=
  (∑ p, y p/legs Q d p q)/𝑽

theorem reverse (Q : Site L) (d y : Site L → ℝ) (q : Site L) :
    (∑ p, y (Q-p-q)/legs Q d p q) = ∑ p, y p/legs Q d p q := by
  refine Fintype.sum_equiv (Equiv.subLeft (Q-q)) _ _ fun p => ?_
  simp only [Equiv.subLeft_apply]
  rw [(full Q d).2 p q,show Q-p-q = Q-q-p by abel]

theorem dual_row (Q : Site L) (d y : Site L → ℝ) (q : Site L) :
    marginal (dual Q d y) q = y q*resolvent Q d q + 2*exchange Q d y q := by
  have hh (p : Site L) : dual Q d y p q =
      (y p/legs Q d p q + y q*(1/legs Q d p q) + y (Q-p-q)/legs Q d p q)/𝑽 := by
    simp only [dual,legs,div_eq_mul_inv,mul_inv_rev]
    ring
  unfold marginal
  simp only [hh,←Finset.sum_div,sum_add_distrib,←mul_sum]
  rw [reverse Q d y q,resolvent,exchange]
  ring

theorem dual_trace (Q : Site L) (hd : ∀ p, 0 ≤ d p) (hy : ∀ p, d p = 0 → y p = 0) :
    2*dualCost Q d y = pairing y (marginal (dual Q d y)) := by
  rw [←dual_eq,weight,←dual_pairing hd hy (dual_full Q d y)]
  simp only [sq,mul_assoc]
  ring

theorem decompose (Q : Site L) (hd : ∀ p, 0 ≤ d p) (hy : ∀ p, d p = 0 → y p = 0) :
    dualCost Q d y = (𝑽/2)*∑ q, (y q^2*resolvent Q d q + 2*y q*exchange Q d y q) := by
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [dual_trace Q hd hy,pairing]
  simp only [dual_row,mul_sum]
  exact sum_congr rfl fun q _ => by ring

end TripleSquare
end Moat
