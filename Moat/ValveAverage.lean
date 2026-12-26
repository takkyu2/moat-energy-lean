module

public import Moat.ValveMix

/-! # The spatial mean bound with no homogeneity assumption
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Valve
open LocalTest Guard Moat.Dual
variable {X I J H : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype H]
    {a b c t : ℝ} {f g : X → ℂ} {F : I → X → ℂ} {G : J → X → ℂ}
    {φ ψ : Wave X}

variable {P : I → I → ℝ}

theorem mean_sum (h : Kernel P) (v : I → ℝ) :
    ∑ i, ∑ j, P i j * v j = ∑ j, v j := by
  rw [sum_comm]
  simp only [← sum_mul,h.column,one_mul]

theorem mean_mass (h : Kernel P) (F : I → X → ℂ) (v : Wave X) :
    ∑ i, localMass (window (P i) F) v = localMass F v := by
  simp_rw [window_mass (h.pos _)]
  exact mean_sum h _

theorem mean_trace (h : Kernel P) (F : I → X → ℂ)
    (hf : ∀ i, weight (F i) ≤ b) (i : I) : trace (window (P i) F) ≤ b := by
  rw [window_trace (h.pos i)]
  refine (sum_le_sum (s:=univ) fun j _ =>
    mul_le_mul_of_nonneg_left (hf j) (h.pos i j)).trans_eq ?_
  rw [← sum_mul,h.row,one_mul]

theorem mix_mass (h : Kernel P) (F : I → X → ℂ) (i : I) (v : Wave X) :
    localMass (window (square P i) F) v = ∑ j, P i j * localMass (window (P j) F) v := by
  rw [window_mass (h.squared.pos i)]
  simp_rw [window_mass (h.pos _),square,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem mean_pull (h : Kernel P) (F : I → X → ℂ) (ha : 0 < a) (v : Wave X) :
    (∑ i, response (window (square P i) F) ha (lower (F i) v)) ≤
      ∑ j, pull (window (P j) F) ha v := by
  refine (sum_le_sum (s:=univ) fun i _ =>
    jensen (h.pos i) (h.row i) _ _ ha (mix_mass h F i) (lower (F i) v)).trans_eq ?_
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [window_pull (h.pos j)]
  exact sum_congr rfl fun i _ => by rw [h.sym i j]

theorem mean_portion (h : Kernel P) (F : I → X → ℂ) (ha : 0 < a)
    (hf : ∀ i, weight (F i) ≤ a) (v : Wave X) :
    (∑ i, response (window (square P i) F) ha (lower (F i) v)) ≤
      Fintype.card I * ‖v‖^2 := by
  refine (mean_pull h F ha v).trans ((sum_le_sum (s:=univ) fun i _ =>
    portion (mean_trace h F hf i) ha v).trans_eq ?_)
  simp

theorem mean_tangent (h : Kernel P) (F : I → X → ℂ) (ha : 0 < a)
    (hf : ∀ i, weight (F i) ≤ b) (hb : b ≤ a) (v : Wave X) :
    4*a*(∑ i, response (window (square P i) F) ha (lower (F i) v)) ≤
      Fintype.card I * ((a+4*b)*‖v‖^2) + localMass F v := by
  refine (mul_le_mul_of_nonneg_left (mean_pull h F ha v) (by positivity : 0 ≤ 4*a)).trans ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ i, ((a+4*b)*‖v‖^2+localMass (window (P i) F) v) := by
      apply sum_le_sum
      intro i _
      have hm := mean_trace h F hf i
      refine (tangent (hm.trans hb) ha v).trans ?_
      gcongr
    _ = _ := by rw [sum_add_distrib,mean_mass h]; simp

end Valve
end Moat
