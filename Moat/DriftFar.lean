module

public import Moat.DriftPositive

/-! # Uniform error of the clipped resolvent and its integral
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Drift

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ
open LZ.Mid
variable {x a b r t : ℝ} {p q k : Momentum}
set_option exponentiation.threshold 5000
variable {v : Bool → Momentum} {d : Bool}
variable {z : Momentum → ℝ}

theorem clip_bound (h : Params x p q) (hz : Change x a q z) :
    |(∫ k in zone, clipped x (denom p a z k)) - (∫ k in zone, clipped x (denom q a 0 k))| ≤
      x^43 := by
  have hx := h.pos
  have hi := (clip_cont h.toSmall p a hz.1).continuousOn.integrableOn_compact
    (μ := 𝕍) zone_compact
  have hh := (clip_cont h.toSmall q a (z := 0) continuous_const).continuousOn.integrableOn_compact
    (μ := 𝕍) zone_compact
  have : IsFiniteMeasure (MeasureTheory.volume.restrict zone) :=
    isFiniteMeasure_restrict.mpr zone_compact.measure_lt_top.ne
  rw [←integral_sub hi hh,←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const (x^44)) ?_).trans ?_
  · exact Eventually.of_forall fun k => (Real.norm_eq_abs _).trans_le
      (clip_diff h.toSmall (global_diff h hz k))
  rw [setIntegral_const,smul_eq_mul]
  exact (mul_le_mul_of_nonneg_right h.zone (pow_nonneg hx.le _)).trans_eq (by field_simp)

theorem fixed_identity (q : Momentum) (a : ℝ) : inverseRow q a 0 = Melt.green q a := by
  ext
  simp [inverseRow,denom,Melt.green]

end Drift
end Moat
