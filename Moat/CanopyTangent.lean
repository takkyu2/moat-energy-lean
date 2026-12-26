module

public import Moat.Asymptotic

/-! # A global tangent inequality between the two normalizations
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Canopy
open Contour Dilute
variable {x y v n β Z C M ε : ℝ} {d : Momentum → ℝ} {u : Repulsion}
local notation "𝑰" => Contour.phaseI
local notation "𝓵" => 𝓝[>] (0:ℝ)
set_option exponentiation.threshold 5000
set_option maxHeartbeats 800000
theorem tangent {γ : ℝ} (hγ : 0 < γ) (u : Repulsion) (hn : 0 < n) (hm : n < 1)
    (hl : 1 < ell n) : -2*𝑰*additiveCoeff γ u n ≤ residual γ u n := by
  have ht := twice_pos hl
  have hr := ratio_pos hγ u hn hm hl
  have he : 𝑰*additiveCoeff γ u n = twiceLog n * (ratio γ u n-1) := by
    rw [←ratio_coeff hγ u hn hl]
    field_simp
    ring
  apply le_of_mul_le_mul_right _ (pow_pos hr 2)
  rw [residual_identity hγ u hn hm hl]
  have hx := mul_nonneg (mul_nonneg ht.le (sq_nonneg (ratio γ u n-1)))
    (show 0 ≤ 2*ratio γ u n+1 by positivity)
  rw [show -2*𝑰*additiveCoeff γ u n = -2*(𝑰*additiveCoeff γ u n) by ring]
  simp only [neg_mul,he]
  linarith only [hx]

end Canopy
end Moat
