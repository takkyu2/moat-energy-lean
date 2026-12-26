module

public import Moat.DriftPositive
public import Moat.DriftIntegral

/-! # Translation of both singular integrals with a small relative error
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

def single (x a : ℝ) (q p : Momentum) (v : Bool → Momentum) (z : Momentum → ℝ) (d : Bool) :=
  ∫ k in box x q 0 d, peak x (denom p a z (k+v d))

theorem split_peaks (h : Params x p q) (ha : 0 < a) (hz : Change x a q z) (hv : Roots x p q v) :
    (∫ k in zone, peak x (denom p a z k)) =
      single x a q p v z false + single x a q p v z true :=
  integrate h hv ((peak_cont h ha hz).integrableOn_compact zone_compact)
    (fun _ _ hk => peak_zero (far h hz hk))

theorem single_integrable (h : Params x p q) (ha : 0 < a) (hz : Change x a q z)
    (hv : Roots x p q v) (i : Bool) :
    IntegrableOn (fun k => peak x (denom p a z (k+v i))) (box x q 0 i) := by
  have hm : Set.MapsTo (fun k => k+v i) (box x q 0 i) zone := by
    intro k hk
    apply box_zone h hv i
    rw [box_mem,add_sub_add_right_eq_sub]
    exact base_mem.mp hk
  exact ((peak_cont h ha hz).comp (continuous_id.add continuous_const).continuousOn hm).integrableOn_compact
    (isCompact_closedBall _ _)

theorem single_diff (h : Params x p q) (ha : 0 < a) (hz : Change x a q z)
    (hv : Roots x p q v) (i : Bool) :
    |single x a q p v z i - single x a q q 0 0 i| ≤
      x^23 * (∫ k in zone, Melt.green q a k) := by
  have ho := origin h.toSmall h.mem
  have hi := single_integrable h.base ha (static h.toSmall q a) ho i
  have hh := Melt.green_integrable q ha
  have hm := box_zone h.base ho i
  have hx := h.pos
  rw [single,single,←integral_sub (single_integrable h ha hz hv i) hi,←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hh.mono_set hm).const_mul (x^23)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_closedBall] with k hk
    simp only [Real.norm_eq_abs,Pi.zero_apply,add_zero]
    have he := (peak_diff h.toSmall (fixed_pos q k ha) (local_diff h hz hv
      (show k ∈ box x q 0 i from hk))).2
    simpa only [denom,Pi.zero_apply,add_zero,Melt.green] using he
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hh ?_ (Eventually.of_forall hm)) (by positivity)
  exact Eventually.of_forall fun k => by
    rw [Melt.green_eq]
    positivity

end Drift
end Moat
