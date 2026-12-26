module

public import Moat.DuetSignal

/-! # Three symmetric legs at fixed total momentum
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
/-- Sum over the three choices of a distinguished leg. -/
def legs (Q : Site L) (d : Site L → ℝ) (p q : Site L) := d p+d q+d (Q-p-q)

omit [NeZero L] in
theorem full (Q : Site L) (d : Site L → ℝ) : Full Q (legs Q d) := by
  constructor
  · intro p q
    rw [legs,legs,show Q-p-q = Q-q-p by abel]
    ring
  intro p q
  rw [legs,legs,show Q-(Q-p-q)-q = p by abel]
  ring

theorem swap (h : Full Q U) (d : Site L → ℝ) :
    (∑ q, ∑ p, d p*U p q) = ∑ q, ∑ p, d q*U p q := by
  rw [sum_comm]
  exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => by rw [h.1 q p]

theorem reflect (h : Full Q U) (d : Site L → ℝ) :
    (∑ q, ∑ p, d (Q-p-q)*U p q) = ∑ q, ∑ p, d q*U p q := by
  rw [←swap h]
  refine sum_congr rfl fun q _ => Fintype.sum_equiv (Equiv.subLeft (Q-q)) _ _ fun p => ?_
  change d (Q-p-q)*U p q = d (Q-q-p)*U (Q-q-p) q
  rw [h.2 p q,show Q-p-q = Q-q-p by abel]

theorem contract (h : Full Q U) (d : Site L → ℝ) :
    (∑ q, ∑ p, legs Q d p q*U p q) = 3 * ∑ q, d q*marginal U q := by
  simp only [legs,add_mul,sum_add_distrib,marginal,mul_sum]
  rw [swap h,reflect h]
  simp only [←mul_sum]
  ring

omit [NeZero L] in
theorem square_full (h : Full Q U) : Full Q (fun p q => U p q^2) :=
  ⟨fun p q => congrArg (·^2) (h.1 p q),fun p q => congrArg (·^2) (h.2 p q)⟩

/-- The convention is the same as in the many-body trial. A coefficient here
is its continuum counterpart divided by the square of the number of sites. -/
def weight (Q : Site L) (d : Site L → ℝ) (U : Kernel L) :=
  𝑽^2/6 * ∑ q, ∑ p, legs Q d p q * U p q^2

theorem weight_eq (h : Full Q U) (d : Site L → ℝ) :
    weight Q d U = 𝑽^2/2 * ∑ q, ∑ p, d (Q-p-q)*U p q^2 := by
  rw [weight,contract (square_full h),reflect (square_full h)]
  simp only [marginal,←mul_sum]
  ring

theorem kinetic_eq (h : Full Q U) :
    weight Q (fun k => Duet.band k^2) U = second (Duet.lift Q U)/2 := by
  rw [weight_eq h,second]
  simp only [Duet.lift,mul_pow]
  ring

theorem positive (Q : Site L) (hd : ∀ p, 0 ≤ d p) (U : Kernel L) : 0 ≤ weight Q d U := by
  have hh (p q : Site L) : 0 ≤ legs Q d p q := add_nonneg (add_nonneg (hd _) (hd _)) (hd _)
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => mul_nonneg (hh _ _) (sq_nonneg _))

theorem split (Q : Site L) (d z : Site L → ℝ) (U : Kernel L) :
    weight Q (d+z) U = weight Q d U + weight Q z U := by
  have hh (p q : Site L) : legs Q (d+z) p q = legs Q d p q + legs Q z p q := by
    simp only [legs,Pi.add_apply]
    ring
  simp only [weight,hh,add_mul,sum_add_distrib,mul_add]

end TripleSquare
end Moat
