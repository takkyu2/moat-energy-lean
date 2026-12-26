module

public import Moat.LaurelLimit

/-! # A normalized replacement estimate from the two deficits
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Jade
variable {τ V m A w G Q R e : ℝ}

theorem control (ht : 0 < τ) (hv : 0 < V)
    (h : τ^2*V*(τ^2*A) ≤ (1200*10^9)*w*G + τ^2*V*(10^16*(τ^2)^2*Q))
    (hg : w*G ≤ 2*e*V^2) (hq : Q ≤ V) (he : e ≤ τ^6) :
    A ≤ 2*10^16*τ^2*V := by
  have h₁ := hg.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by norm_num)) (sq_nonneg V))
  apply le_of_mul_le_mul_left _ (show 0 < τ^4*V by positivity)
  linarith only [h,h₁,mul_le_mul_of_nonneg_left hq (show 0 ≤ τ^6*V by positivity),
    show 0 ≤ τ^6*V^2 by positivity]

def factor := (16*10^15/Contour.phaseI + 2*10^18)

theorem shrink (ht : 0 < τ) (ht' : τ ≤ 1) (hv : 0 < V) (hn : 0 < m)
    (h : R ≤ 2*10^15*m*(8*e*V/Contour.phaseI)+96*m*A)
    (ha : A ≤ 2*10^16*τ^2*V) (he : e ≤ τ^6) :
    R ≤ factor*τ^2*(m*V) := by
  have hi := Contour.phaseI_pos
  have he' : e ≤ τ^2 := he.trans (pow_le_pow_of_le_one ht.le ht' (by decide))
  unfold factor
  have hh := mul_le_mul_of_nonneg_left he' (show 0 ≤ m*V/Contour.phaseI by positivity)
  simp only [div_eq_mul_inv] at hh h ⊢
  linarith only [h,hh,mul_le_mul_of_nonneg_left ha hn.le,show 0 ≤ τ^2*m*V by positivity]

end Jade
end Moat
