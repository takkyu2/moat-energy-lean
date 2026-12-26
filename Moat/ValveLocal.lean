module

public import Moat.ValveCover

/-! # Local normalization of arbitrary density fluctuations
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

variable {P : I → I → ℝ} {D : ℝ}
namespace Mesh
variable (h : Mesh P b D)
include h

theorem inverse_bound (F : I → X → ℂ) (ha : 0 < a) (v y : I) (w : Wave X) :
    P v y * response (window (square P y) F) ha w ≤
      D*b*response (window (P v) F) ha w := by
  have hb := h.height
  have hd := h.size
  have hp : 0 < D*b := by positivity
  rw [← div_le_iff₀' hp, mul_div_right_comm]
  refine compare _ _ ha ha (div_nonneg (h.pos _ _) hp.le) ?_ w
  intro u
  rw [div_mul_eq_mul_div,div_le_iff₀' hp]
  exact h.charge_bound F ha v y u

theorem pair (F : I → X → ℂ) (ha : 0 < a) (q v y : I) (w : Wave X) :
    P q y * response (window (square P y) F) ha w * P v y^3 ≤
      (D*b)^2 * (square P q v * (P v y * response (window (P v) F) ha w)) := by
  have h₁ := h.product y q v
  rw [h.sym y q,h.sym y v] at h₁
  have h₂ := h.inverse_bound F ha v y w
  have hs := mul_le_mul h₁ h₂ (mul_nonneg (h.pos _ _) (response_nonneg ..))
    ((mul_nonneg (h.pos _ _) (h.pos _ _)).trans h₁)
  linarith only [mul_le_mul_of_nonneg_right hs (h.pos v y)]

theorem point (F : I → X → ℂ) (ha : 0 < a) (q y : I) (w : Wave X) :
    P q y * response (window (square P y) F) ha w ≤
      D^4 * ∑ v, square P q v * (P v y * response (window (P v) F) ha w) := by
  have hb := h.height
  have ht := sum_le_sum (s:=univ) fun v _ => h.pair F ha q v y w
  rw [← mul_sum,← mul_sum] at ht
  have he := mul_le_mul_of_nonneg_left (h.third y)
    (mul_nonneg (h.pos q y) (response_nonneg (window (square P y) F) ha w))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < b^2)
  linarith only [he,mul_le_mul_of_nonneg_left ht (sq_nonneg D)]

theorem nearby (F : I → X → ℂ) (ha : 0 < a) (hf : ∀ i, weight (F i) ≤ a)
    (q : I) (w : Wave X) :
    (∑ y, P q y * response (window (square P y) F) ha (lower (F y) w)) ≤ D^4*‖w‖^2 := by
  refine (sum_le_sum (s:=univ) fun y _ => h.point F ha q y (lower (F y) w)).trans ?_
  rw [← mul_sum,sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    _ ≤ ∑ v, square P q v * ‖w‖^2 := by
      apply sum_le_sum
      intro v _
      rw [← mul_sum,← window_pull (h.pos v)]
      exact mul_le_mul_of_nonneg_left (portion (mean_trace h.toKernel F hf v) ha w)
        (h.squared.pos _ _)
    _ = _ := by rw [← sum_mul,h.squared.row,one_mul]

theorem local_mean (F : I → X → ℂ) (ha : 0 < a) (hf : ∀ i, weight (F i) ≤ a)
    (q : I) (w : Wave X) :
    (∑ y, square P q y * response (window (square P y) F) ha (lower (F y) w)) ≤
      D^4*‖w‖^2 := by
  conv => lhs;arg 2;ext y;lhs;rw [square]
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum]
  exact (sum_le_sum (s:=univ) fun v _ =>
    mul_le_mul_of_nonneg_left (h.nearby F ha hf v w) (h.pos q v)).trans_eq
    (by rw [← sum_mul,h.row,one_mul])

end Mesh
end Valve
end Moat
