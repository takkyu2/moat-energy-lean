module

public import Moat.SapAnchor

/-! # Scalar budgets for sharp readout and the combined quadratic energy
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Birch
variable {n V ε c N D F A H E T R Y Y₀ J P Q M : ℝ}

theorem readout (hn : 0 < n) (hv : 0 < V) (he : 0 < ε)
    (hN : N ≤ F+D) (hD : D ≤ ε*(n*V)) (hc : c ≤ ε*n)
    (hP : P ≤ ε*(n*V)) (h₀ : 3*F ≤ 4*Y₀+V*(n+12*c)+4*P)
    (hA : A ≤ 3*(n*V)) (ht : 0 ≤ T) (hT : T ≤ ε^2*(n*V))
    (h₁ : (Y-Y₀)^2 ≤ A*T) :
    3*N ≤ 4*Y+(1+27*ε)*(n*V) := by
  have hh := h₁.trans (mul_le_mul hA hT ht (by positivity))
  have hr : Y₀-Y ≤ 2*ε*(n*V) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sub_sq_comm]
    exact hh.trans (by nlinarith only [show 0 ≤ ε^2*n^2*V^2 by positivity])
  linarith only [hN,hD,hP,h₀,hr,mul_le_mul_of_nonneg_right hc hv.le]

theorem budget (hn : 0 < n) (hv : 0 < V) (he : 0 < ε) (he' : ε ≤ 1)
    (hF : F ≤ (1+ε)*(n*V)) (hJ : J ≤ ε*(n*V))
    (hM : 4*n*M ≤ (1+ε)*(n*V+F+J)+4*n*((ε+ε^2)*V)) :
    M ≤ (1+10*ε)/2*V := by
  have ha := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (le_refl (n*V)) hF) hJ) (by positivity : 0 ≤ 1+ε)
  have hb := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right he.le he') (by positivity : 0 ≤ n*V)
  apply le_of_mul_le_mul_left _ (show 0 < 4*n by positivity)
  linarith only [hb,hM,ha,show 0 ≤ ε*(n*V) by positivity]

theorem scale (h : E+T+R ≤ ε*n) (hv : 0 < V) (hp : P ≤ E*V)
    (hq : Q ≤ T*V) (hh : H ≤ R*V) :
    P+Q+H ≤ ε*(n*V) := by
  exact (add_le_add (add_le_add hp hq) hh).trans (by
    rw [←add_mul,←add_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right h hv.le)

end Birch
end Moat
