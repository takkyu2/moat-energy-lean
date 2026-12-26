module

public import Moat.TripleDual

/-! # Exact square completion and the finite-box form of (MF5)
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
theorem polarize (Q : Site L) (d : Site L → ℝ) (U T : Kernel L) :
    weight Q d (U-T) = weight Q d U + weight Q d T -
      𝑽^2/3*(∑ q, ∑ p, legs Q d p q*T p q*U p q) := by
  simp only [weight,Pi.sub_apply,mul_sum,←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => ?_
  ring

theorem complete (hd : ∀ p, 0 ≤ d p) (hy : ∀ p, d p = 0 → y p = 0) (hu : Full Q U) :
    weight Q d U = pairing y (marginal U) - dualCost Q d y +
      weight Q d (U-dual Q d y) := by
  rw [polarize,dual_eq,dual_pairing hd hy hu]
  ring

theorem marginal_pair (t : ℝ) (f y : Site L → ℝ) (U : Kernel L) :
    pairing y (marginal U) = 2*t*pairing y f + pairing y (Duet.residual t f U) := by
  simp only [pairing,Duet.residual,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  ring

theorem mf5 (hd : ∀ p, 0 ≤ d p) (hy : ∀ p, d p = 0 → y p = 0) (hu : Full Q U)
    (f : Site L → ℝ) (t : ℝ) :
    weight Q d U = 2*t*pairing y f - dualCost Q d y + pairing y (Duet.residual t f U) +
      weight Q d (U-dual Q d y) := by
  rw [complete hd hy hu,marginal_pair t f]
  ring

theorem pairing_self (y : Site L → ℝ) : pairing y y = first y := by
  simp only [pairing,first,sq]

theorem soft (hv : 0 < v) (y z : Site L → ℝ) :
    pairing y z + v/2*first z = -first y/(2*v) + v/2*first (z+v⁻¹ • y) := by
  simp only [pairing,first,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,
    ←sum_add_distrib]
  rw [←Finset.sum_neg_distrib,Finset.sum_div,←sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  field_simp
  ring

end TripleSquare
end Moat
