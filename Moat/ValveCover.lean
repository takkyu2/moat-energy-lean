module

public import Moat.ValveAverage

/-! # Weighted inverse estimates from one local product inequality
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

/-- A reproducing inequality for two translates, relative to the height b. -/
structure Mesh (P : I → I → ℝ) (b D : ℝ) : Prop extends Kernel P where
  height : 0 < b
  size : 1 ≤ D
  diag : ∀ i, P i i = b
  upper : ∀ i j, P i j ≤ b
  product : ∀ i j k, P i j * P i k ≤ D*b*square P j k

namespace Mesh
variable (h : Mesh P b D)
include h

theorem second (y : I) : b ≤ D*(∑ v, P v y^2) := by
  have he : square P y y = ∑ v, P v y^2 :=
    sum_congr rfl fun v _ => by rw [h.sym y v,sq]
  have ha := h.product y y y
  rw [he,h.diag] at ha
  apply le_of_mul_le_mul_left _ h.height
  linarith only [ha]

theorem third (y : I) : b^2 ≤ D^2*(∑ v, P v y^3) := by
  have hb := h.height
  have hd := h.size
  have hs := pow_le_pow_left₀ hb.le (h.second y) 2
  have ht := sum_mul_sq_le_sq_mul_sq univ (fun v => √(P v y))
    (fun v => √(P v y)*P v y)
  have hc (v : I) : √(P v y)*(√(P v y)*P v y) = P v y^2 := by
    rw [← mul_assoc,Real.mul_self_sqrt (h.pos _ _),sq]
  have hf (v : I) : (√(P v y)*P v y)^2 = P v y^3 := by
    rw [mul_pow,sq_sqrt (h.pos _ _)]
    ring
  simp only [hc,hf,sq_sqrt (h.pos _ _),h.column,one_mul] at ht
  rw [mul_pow] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left ht (sq_nonneg _))

theorem charge_bound (F : I → X → ℂ) (ha : 0 < a) (v y : I) (w : Wave X) :
    P v y * charge (window (P v) F) a w ≤
      D*b*charge (window (square P y) F) a w := by
  have hb := h.height
  have hk := h.size
  rw [charge,charge,window_mass (h.pos v),window_mass (h.squared.pos y),mul_add,mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_right
    ((h.upper _ _).trans (le_mul_of_one_le_left hb.le hk)) (by positivity)) ?_
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.product ..) (sq_nonneg _)

end Mesh
end Valve
end Moat
