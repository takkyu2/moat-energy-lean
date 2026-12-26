module

public import Moat.OpalAxis

/-! # Choosing the testing arc smaller than the target scale
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Opal
variable {τ V w A G Q M e : ℝ}

theorem together_tail (ht : 0 < τ) (ht' : τ ≤ 1) (hv : 0 < V)
    (h : τ^3*V*(τ^2*A) ≤ (1200*10^9)*w*G + τ^3*V*(10^16*(τ^3)^2*Q))
    (hg : w*G ≤ 2*e*V^2) (hq : Q ≤ V) (he : e ≤ τ^10) :
    A ≤ 2*10^16*τ^4*V := by
  have he' := he.trans (pow_le_pow_of_le_one ht.le ht' (by decide : 9 ≤ 10))
  have h₁ := hg.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he' (by norm_num)) (sq_nonneg V))
  apply le_of_mul_le_mul_left _ (show 0 < τ^5*V by positivity)
  linarith only [h,h₁,mul_le_mul_of_nonneg_left hq (show 0 ≤ τ^9*V by positivity),
    show 0 ≤ τ^9*V^2 by positivity]

theorem individual (ht : 0 < τ) (ht' : τ ≤ 1) (hv : 0 < V)
    (h : V*(τ^2*M) ≤ (12*10^18)*w*G + 10^14*V*A)
    (hg : w*G ≤ 2*e*V^2) (ha : A ≤ 2*10^16*τ^4*V) (he : e ≤ τ^10) :
    M ≤ 3*10^30*τ^2*V := by
  have he' := he.trans (pow_le_pow_of_le_one ht.le ht' (by decide : 4 ≤ 10))
  have h₁ := hg.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he' (by norm_num)) (sq_nonneg V))
  apply le_of_mul_le_mul_left _ (show 0 < τ^2*V by positivity)
  linarith only [h,h₁,mul_le_mul_of_nonneg_left ha hv.le,
    show 0 ≤ τ^4*V^2 by positivity]

end Opal
end Moat
