module

public import Moat.LZRows
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # An integrable tilted contour weight for the response and the logarithmic finite part
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour MeasureTheory

namespace LZ

def tilt (q : Momentum) := √(J q) * √(√(J q))

variable {q : Momentum} {z : ℝ}

theorem J_le (q : Momentum) : J q ≤ 1 := abs_sin_le_one _

theorem cost_le (q : Momentum) : cost q ≤ 16 := by
  unfold cost
  nlinarith [J_le q,pi_lt_four,pi_pos]

theorem J_le_cost (q : Momentum) : J q ≤ cost q := by
  have h : 0 ≤ J q := abs_nonneg _
  unfold cost
  nlinarith [pi_gt_three]

theorem J_inside : OnArcs (fun q => 0 < J q) :=
  fun e _ hz => J_pos e (Set.Ioo_subset_Ioc_self hz)

theorem tilt_pos (h : 0 < J q) : 0 < tilt q := by
  unfold tilt
  positivity

theorem tilt_sq (h : 0 < J q) : tilt q ^ 2 = J q * √(J q) := by
  rw [tilt,mul_pow,sq_sqrt h.le,sq_sqrt (sqrt_nonneg _)]

theorem sx_ge (hz : z ∈ Set.Icc (0:ℝ) 1) : 1/2 ≤ sx z := by
  obtain ⟨ha,hb⟩ := coord_bound hz
  exact le_sqrt_of_sq_le (by nlinarith)

theorem sy_ge (hz : z ∈ Set.Icc (0:ℝ) 1) : 1/2 ≤ sy z :=
  le_sqrt_of_sq_le (by linarith [pow_le_one₀ hz.1 hz.2 (n := 4)])

theorem base_le (hz : z ∈ Set.Icc (0:ℝ) 1) : baseWeight z ≤ 1 := by
  have h := sx_pos hz
  have h' := sy_pos hz
  rw [baseWeight,div_le_one (by positivity)]
  calc
    _ ≤ ((2:ℝ)*3)^2*(1/2)*(1/2) := by norm_num
    _ ≤ _ := by gcongr <;> first | exact sx_ge hz | exact sy_ge hz | exact pi_gt_three.le

theorem J_ge (e : Arc) (hz : z ∈ Set.Icc (0:ℝ) 1) : z^2 / 4 ≤ J (arc e z) := by
  rw [jacobian_y]
  split
  · linarith [sx_ge hz,pow_le_one₀ hz.1 hz.2 (n := 2)]
  · nlinarith [sy_ge hz,sq_nonneg z]

theorem tilt_ge (e : Arc) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    z*√z / 4 ≤ tilt (arc e z) := by
  have ht : z/2 ≤ √(J (arc e z)) := le_sqrt_of_sq_le (by linarith [J_ge e hz])
  have ht' : √z/2 ≤ √(√(J (arc e z))) := by
    apply le_sqrt_of_sq_le
    rw [div_pow,sq_sqrt hz.1]
    linarith [hz.1]
  rw [tilt,show z*√z/4 = z/2 * (√z/2) by ring]
  exact mul_le_mul ht ht' (by positivity) (sqrt_nonneg _)

theorem tilt_integrable : ArcIntegrable (fun q => (tilt q)⁻¹) := by
  intro e
  have hi : IntegrableOn (fun z : ℝ => z^(-(1/2) : ℝ)) (Set.Ioo (0:ℝ) 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
  have ha := (continuous_arc e).measurable
  have hm := density_measurable
  refine Integrable.mono' (hi.const_mul 4) ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold tilt J
    fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  have hp := hz.1
  have hj := J_inside e z hz
  have ht := tilt_pos hj
  have hh := Set.Ioo_subset_Icc_self hz
  rw [Real.norm_eq_abs,abs_of_pos (mul_pos (density_pos hz) (inv_pos.mpr ht)),
    rpow_neg hp.le,←sqrt_eq_rpow,←div_eq_mul_inv,←div_eq_mul_inv,
    div_le_div_iff₀ ht (sqrt_pos.mpr hp)]
  have hd : Contour.density z ≤ z := by
    rw [Contour.density]
    exact mul_le_of_le_one_right hp.le (base_le hh)
  nlinarith [tilt_ge e hh,sqrt_nonneg z]

theorem tilt_mass_pos : 0 < omega (fun q => (tilt q)⁻¹) :=
  omega_pos tilt_integrable fun e z hz => inv_pos.mpr (tilt_pos (J_inside e z hz))

end LZ
end Moat
