module

public import Moat.CanopyHard
public import Moat.CanopyNormalize

/-! # An unconditional upper bound with the entire additive constant
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Canopy
open Contour Dilute Ruler
variable {x y v n β Z C M ε : ℝ} {d : Momentum → ℝ} {u : Repulsion}
local notation "𝑰" => Contour.phaseI
local notation "𝓵" => 𝓝[>] (0:ℝ)
set_option exponentiation.threshold 5000
set_option maxHeartbeats 800000
theorem estimate (u : Repulsion) (hε : 0 < ε) :
    ∀ᶠ n in 𝓵, reduced u n ≤ E₀ n/𝑰 + (constantTerm u+ε)*E₁ n := by
  have h := Canopy.reserve (constantTerm u+ε/2)
  filter_upwards [Dilute.small,upper u (half_pos hε),
    h.eventually (ge_mem_nhds (show constantTerm u+ε/2 < constantTerm u+ε by
      linarith only [hε]))] with n hn hu hc
  rw [aim_eq _ hn.1 hn.2.2] at hu
  exact hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc
    (div_nonneg (base_pos hn.1 hn.2.2).le (twice_pos hn.2.2).le)))

end Canopy
end Moat
