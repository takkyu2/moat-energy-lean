module

public import Moat.FringeEstimate
public import Moat.BeltCost

/-! # Cauchy summation in the paid leg of a family of fractional windows
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Fringe
open Moat.Chords Moat.Mirror Moat.Spectral
variable {L N : ℕ} [NeZero L] {k q p : Site L} {Z S R : Finset (Site L)}
    {x z α t u a b r d A M C : ℝ} {ψ : Wave (Site L)} {f g : Site L → ℝ}

variable {K : Square L} {β ε δ ρ : ℝ}


variable {J : Type} [Fintype J] {m n : J → Site L → ℝ} {c v : J → ℝ}

theorem charge (hm : ∀ i k, 0 ≤ m i k) (ht : ∀ k, ∑ i, m i k ≤ 1)
    (hc : ∀ i, 0 < c i) (hh : ∀ i k, m i k ≠ 0 → c i ≤ height k) (ψ : Wave (Site L)) :
    (∑ i, c i^2 * fee ψ (m i)) ≤ kinetic ψ := by
  rw [kinetic_eq]
  simp only [fee,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  rw [←sq_abs (Moat.g (momentum k))]
  change _ ≤ height k ^ 2 * _
  refine le_trans ?_ (mul_le_of_le_one_left (by positivity) (ht k))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  by_cases h : m i k = 0
  · simp [h]
  rw [mul_left_comm (c i ^ 2)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (hc i).le (hh i k h) _) (sq_nonneg _)) (hm i k)

def pieces (m n : J → Site L → ℝ) (k q : Site L) := ∑ i, m i k * n i q

theorem separate (K : Square L) (m n : J → Site L → ℝ) :
    bill K (pieces m n) = ∑ i, bill K (rank (m i) (n i)) := by
  simp only [bill,rank,pieces,sum_mul]
  conv => lhs;arg 2;ext k;rw [sum_comm]
  rw [sum_comm]

theorem series (h : estimate ψ a C K) (hC : 0 ≤ C)
    (hm : ∀ i k, 0 ≤ m i k) (ht : ∀ k, ∑ i, m i k ≤ 1)
    (hc : ∀ i, 0 < c i) (hh : ∀ i k, m i k ≠ 0 → c i ≤ height k ∧ height k ≤ 3*c i)
    (hn : ∀ i q, 0 ≤ n i q ∧ n i q ≤ 1)
    (hr : ∀ i, 0 ≤ v i ∧ v i ≤ 1 ∧ a ≤ 3*c i*v i)
    (hu : ∀ i q, n i q ≠ 0 → height q ≤ 3*c i*v i) :
    bill K (pieces m n) ^ 2 ≤ 9*C*(∑ i, v i) * kinetic ψ := by
  rw [separate]
  have hw (i : J) : 0 ≤ 9*C*v i := mul_nonneg (by positivity) (hr i).1
  have hp (i : J) : 0 ≤ c i^2 * fee ψ (m i) :=
    mul_nonneg (sq_nonneg _) (fee_nonneg _ (hm i))
  refine (Localized.cross_sum _ _ _ hw hp ?_).trans ?_
  · intro i
    have h0 := hc i
    refine (h (3*c i) _ (hr i).2.2 (mul_le_of_le_one_right (by positivity) (hr i).2.1)
      _ _ (fun k => ⟨hm i k,(single_le_sum (f:=fun j => m j k) (fun j _ => hm j k)
        (mem_univ i)).trans (ht k)⟩) (hn i) (fun k h => (hh i k h).2) (hu i)).trans_eq ?_
    ring
  · conv => rhs;rw [mul_sum]
    exact mul_le_mul_of_nonneg_left (charge hm ht hc (fun i k h => (hh i k h).1) ψ)
      (sum_nonneg fun i _ => hw i)

end Fringe
end Moat
