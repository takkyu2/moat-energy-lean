module

public import Moat.RayNormal

/-! # The operator bound in the averaged normal term
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Ray
open Moat.Spectral Moat.Dual Moat.Mirror
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    {r a b c d t s : ℝ} {ψ : Wave (Site L)} {f g h p q : Site L → ℝ}
    {T U : Mirror.Test I L}

variable {H : J → Site L → ℝ} {A : J → Mirror.Test I L}


def product (h g : Site L → ℝ) (k : Site L) := h k * g k

theorem normal_sum (hr : 1 < r) (ht : ∀ i x, idle r (A i x))
    (hb : ∀ i x w, ‖A i x w‖ ≤ b * ‖w‖)
    (p f : Site L → ℝ) (H : J → Site L → ℝ) (ψ : Wave (Site L)) :
    (∑ t, p t * ∑ k, extra r f H A ψ t k) ≤
      ∑ i, ∑ j, √(area p) * √(area (product (H i) (H j))) * (b^2*Spectral.mass ψ f) := by
  simp only [expand,mul_sum]
  rw [collect]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have hp := Spectral.mass_nonneg ψ f
  simpa only [mul_sum,product] using pairing p (product (H i) (H j))
    (cross r f (A i) (A j) ψ) (by positivity : 0 ≤ b^2*Spectral.mass ψ f)
    (cross_sum hr (ht i) (ht j) (hb i) (hb j) f ψ)

theorem norm_product (hf : ∀ k, |f k| ≤ a) (g : Site L → ℝ) :
    √(area (product f g)) ≤ a * √(area g) := by
  have ha := (abs_nonneg _).trans (hf 0)
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,sq_sqrt (area_nonneg _),area,area,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [product,mul_pow,←sq_abs (f k)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hf k) 2) (sq_nonneg _)

end Ray
end Moat
