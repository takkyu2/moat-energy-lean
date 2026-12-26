module

public import Moat.OnyxResult

/-! # Recovering the entire trimer budget from the two saturated inequalities
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Onyx
variable {m V Q R t e δ a b d : ℝ}

def amount := 2*Jade.factor+16*10^19

def tolerance := (10^15+2*amount+8/Contour.phaseI)

theorem amount_pos : 0 < amount := by
  unfold amount Jade.factor
  have := Contour.phaseI_pos
  positivity

theorem budget (hn : 0 < m) (hv : 0 < V) (ht : 0 < t) (he : e ≤ t) (he' : e ≤ 1)
    (hδ : δ ≤ t)
    (hq : 4*Q ≤ (1+2*e)*V) (hr : 4*m*R ≤ (1+9*e)*V)
    (hh : (2+11*e)*V-4*(Q+m*R) ≤ 8*δ*V/Contour.phaseI)
    (he₀ : 0 ≤ e) :
    |(2*m)^2*R - m*V| ≤ (9+8/Contour.phaseI)*t*(m*V) ∧
      (2*m)^2*R ≤ 10*(m*V) := by
  have hi := Contour.phaseI_pos
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hv.le) hn.le
  have h₂ := mul_le_mul_of_nonneg_right hδ (by positivity : 0 ≤ m*V/Contour.phaseI)
  have h₃ : 0 ≤ t/Contour.phaseI*(m*V) := by positivity
  have h₄ := mul_le_mul_of_nonneg_right hh hn.le
  simp only [div_eq_mul_inv] at h₂ h₃ h₄ ⊢
  refine ⟨abs_le.mpr ⟨?_,?_⟩,?_⟩
  · linarith only [h₂,h₄,mul_le_mul_of_nonneg_right hq hn.le,
      show 0 ≤ e*m*V by positivity,show 0 ≤ t*m*V by positivity]
  · linarith only [h₁,h₃,mul_le_mul_of_nonneg_right hr hn.le]
  linarith only [mul_le_mul_of_nonneg_right hr hn.le,
    mul_le_mul_of_nonneg_right he' (mul_pos hn hv).le]

theorem normalize (ht : 0 < t) (hv : 0 < V)
    (h₁ : |a-V| ≤ (9+8/Contour.phaseI)*t*V)
    (h₂ : a ≤ 10*V) (h₃ : b ≤ 4*4000000^2*V)
    (h₄ : |a-b| ≤ t*(a+b)+1/t*d)
    (hd : d ≤ 2*amount*t^2*V) :
    |b-V| ≤ tolerance*t*V := by
  have h₅ : 1/t*d ≤ 2*amount*t*V := by
    rw [one_div,inv_mul_le_iff₀ ht]
    linarith only [hd]
  apply (abs_sub_le b a V).trans
  rw [abs_sub_comm b a]
  unfold tolerance
  linarith only [h₁,h₄,h₅,mul_le_mul_of_nonneg_left h₂ ht.le,
    mul_le_mul_of_nonneg_left h₃ ht.le,mul_pos ht hv]

end Onyx
end Moat
