module

public import Moat.BalancePolar
public import Moat.ProfilePenalty

/-! # The exact diagonal shift after integrating the end momentum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Balance

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ
variable {a b t : ℝ} {q : Momentum}

def lateral (q : Momentum) (t : ℝ) (D : Momentum) : Momentum := (D.1,moved D q t)

theorem scales_lateral (h : 0 < J q) (t : ℝ) :
    Scales (lateral q t) (1 / J q) := by
  have hy : (grad q).2 ≠ 0 := neg_ne_zero.mpr (abs_pos.mp h)
  let f : ℝ → ℝ → ℝ := fun x y => t + ((grad q).1*x + (grad q).2*y)
  have hf : ∀ x, Measure.map (f x) 𝕍 = ENNReal.ofReal (1 / J q) • 𝕍 := by
    intro x
    simpa only [f,abs_inv,grad,abs_neg,J,one_div] using (scales_translate hy
      ((grad q).1*x) t).map_eq
  have h₁ := (MeasurePreserving.id (𝕍 : Measure ℝ)).skew_product
    (g := f) (μc := 𝕍) (by unfold f Function.uncurry; fun_prop) (Eventually.of_forall hf)
  rw [Measure.prod_smul_right] at h₁
  exact h₁

theorem plane_eq (hj : 0 < J q) (ht : t ≠ 0) (D : Momentum) :
    plane (t^2) (t^2+2*cost q) (lateral q t D) = 2 * penalty D q t := by
  have hc : 0 < cost q := mul_pos (by positivity) hj
  have ha : 0 < a₀ D q t := by unfold a₀; positivity
  have hb := a₁_pos D hc t
  have he : D.1^2+(moved D q t)^2+t^2 = a₀ D q t := by rw [a₀];ring
  simp only [plane,lateral,←add_assoc,he,penalty,←show a₁ D q t = a₀ D q t+2*cost q from rfl]
  field_simp
  rw [a₁]
  ring

theorem integrated (hj : 0 < J q) (ht : t ≠ 0) :
    (∫ D, 2 * penalty D q t) = 1/J q * (π * (log (t^2+2*cost q) - log (t^2))) := by
  have hc : 0 < cost q := mul_pos (by positivity) hj
  have h₁ := sq_pos_of_ne_zero ht
  have h₂ : t^2 < t^2+2*cost q := lt_add_of_pos_right _ (by positivity)
  have hh := (scales_integral (by positivity : 0 ≤ 1/J q) (scales_lateral hj t)
    (plane_integrable h₁ h₂)).2
  simp_rw [plane_eq hj ht,plane_integral h₁ h₂] at hh
  exact hh

end Balance
end Moat
