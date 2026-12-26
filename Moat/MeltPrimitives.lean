module

public import Moat.FiniteIntegrals

/-! # Radial primitives for a massive two-particle resolvent
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Melt

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ

variable {a s : ℝ} {q : Momentum}

def slope (a s : ℝ) := 2*s/(s^2+a^2)^2
def main (a s : ℝ) := s^2 * slope a s
def primitive (a s : ℝ) := log (s^2+a^2) + a^2/(s^2+a^2)

theorem smooth_slope (ha : 0 < a) : Continuous (slope a) := by
  unfold slope
  exact (continuous_const.mul continuous_id).div
    ((continuous_id.pow 2).add continuous_const |>.pow 2) (fun _ => by dsimp; positivity)

theorem smooth_main (ha : 0 < a) : Continuous (main a) :=
  (continuous_id.pow 2).mul (smooth_slope ha)

theorem mass_deriv (ha : 0 < a) (s : ℝ) :
    HasDerivAt (fun t => -1/(t^2+a^2)) (slope a s) s := by
  have he := ((hasDerivAt_id' s).pow 2).add_const (a^2)
  convert! (hasDerivAt_const s (-1:ℝ)).div he (by dsimp; positivity) using 1
  norm_num [slope]

theorem main_deriv (ha : 0 < a) (s : ℝ) : HasDerivAt (primitive a) (main a s) s := by
  have he := ((hasDerivAt_id' s).pow 2).add_const (a^2)
  have hh : s^2+a^2 ≠ 0 := by positivity
  convert! (he.log hh).add ((hasDerivAt_const s (a^2)).div he hh) using 1
  norm_num [main,slope]
  field_simp
  ring

theorem slope_integral (ha : 0 < a) (hs : s ≤ 8) :
    (∫ t in Set.Icc s 8, slope a t) = 1/(s^2+a^2) - 1/(64+a^2) := by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hs,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => mass_deriv ha x)
      ((smooth_slope ha).intervalIntegrable ..)]
  norm_num
  ring

theorem main_integral (ha : 0 < a) :
    (∫ s in Set.Ioc (0:ℝ) 8, main a s) =
      log (64+a^2) - 2*log a - 1 + a^2/(64+a^2) := by
  rw [←intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 8),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => main_deriv ha x)
      ((smooth_main ha).intervalIntegrable ..)]
  norm_num [primitive,log_pow,ha.ne']
  ring

end Melt
end Moat
