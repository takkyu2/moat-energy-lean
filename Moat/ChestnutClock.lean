module

public import Moat.ChestnutPick
public import Moat.AcornClock

/-! # The endpoint smoothing and angular scales vanish along physical density
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Chestnut
open Contour Dilute Ruler Canopy
variable {a ξ τ ε d q K K' ρ : ℝ} {u : Repulsion}
local notation "𝑰" => Contour.phaseI
local notation "𝓵" => 𝓝[>] (0:ℝ)
local notation "𝑷" => Truncated.parameter u
set_option exponentiation.threshold 6000
set_option maxHeartbeats 1000000

variable {C : ℝ} {φ : Momentum → ℝ}

theorem width : Tendsto W 𝓵 (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ Canopy.vanish
  · filter_upwards [Canopy.base] with ρ s using s.width.pos.le
  filter_upwards [Canopy.base] with ρ s using s.width.le (s.unit.div s.log_base)

theorem shift (hC : 0 < C) :
    Tendsto (fun ρ => C*((W ρ)⁻¹*(12*(2*(2*((8:ℕ):ℝ)*(X ρ^800*Y ρ^(-2500000000:ℤ)))))))
      𝓵 (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ Canopy.vanish
  · filter_upwards [Canopy.base] with ρ s
    have := s.width.pos
    exact mul_nonneg hC.le (mul_nonneg (inv_nonneg.mpr this.le)
      (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) s.motion.pos.le)))
  filter_upwards [Canopy.base,infinity.eventually (spans_eventually hC)] with ρ s hc
  exact ((s.fixed hc).mul (s.width.inv.mul ((s.C 12).mul ((s.C 2).mul s.motion)))).le
    (s.unit.div s.log_base)

theorem angle : Tendsto (fun ρ => Y ρ^(-50000000:ℤ)) 𝓵 (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ Canopy.vanish
  · filter_upwards [Canopy.base] with ρ s using s.tolerance_integral.pos.le
  filter_upwards [Canopy.base] with ρ s using s.tolerance_integral.le (s.unit.div s.log_base)

end Chestnut
end Moat
