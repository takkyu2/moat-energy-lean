module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord

public import Moat.BalanceRadial

/-! # The logarithmic difference on the entire plane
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

def plane (a b : ℝ) (D : Momentum) :=
  1/(D.1^2+D.2^2+a) - 1/(D.1^2+D.2^2+b)

theorem polar (a b : ℝ) (p : Momentum) :
    p.1 • plane a b (polarCoord.symm p) = slope a b p.1 * (fun _ : ℝ => (1:ℝ)) p.2 := by
  have he : (p.1*cos p.2)^2 + (p.1*sin p.2)^2 = p.1^2 := by
    rw [mul_pow,mul_pow,←mul_add,cos_sq_add_sin_sq,mul_one]
  simp only [smul_eq_mul,plane,polarCoord_symm_apply,he,slope,mul_one]

theorem plane_integral (ha : 0 < a) (hab : a < b) :
    (∫ D, plane a b D) = π*(log b - log a) := by
  rw [←integral_comp_polarCoord_symm]
  simp_rw [polar]
  rw [polarCoord_target,Measure.volume_eq_prod,setIntegral_prod_mul (slope a b)
    (fun _ : ℝ => (1:ℝ)),radial_integral ha hab,setIntegral_const,
    Real.volume_real_Ioo,max_eq_left (by linarith [pi_pos]),smul_eq_mul]
  ring

theorem plane_integrable (ha : 0 < a) (hab : a < b) : Integrable (plane a b) := by
  by_contra hn
  have hp := mul_pos pi_pos (sub_pos.mpr (log_lt_log ha hab))
  rw [←plane_integral ha hab,integral_undef hn] at hp
  exact lt_irrefl _ hp

end Balance
end Moat
