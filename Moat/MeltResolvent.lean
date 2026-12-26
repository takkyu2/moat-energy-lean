module

public import Moat.MeltLayers
public import Moat.MeltRemainder
public import Moat.MeltEndpoint

/-! # Identification of the finite part for a positive mass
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

def normalized (q : Momentum) (a : ℝ) := (∫ k in zone, green q a k) / (2*π)^2
def reduced (q : Momentum) (a : ℝ) := normalized q a - log (1/a)/(π*J q)

theorem decompose (hi : IntegrableOn (distortion q) (Set.Ioc 0 8))
    (hj : 0 < J q) (ha : 0 < a) :
    (∫ s in Set.Ioc (0:ℝ) 8, area q s * slope a s) =
      remainder q a + 2*π/J q * (∫ s in Set.Ioc (0:ℝ) 8, main a s) := by
  have hm : IntegrableOn (main a) (Set.Ioc 0 8) :=
    (smooth_main ha).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [remainder,← integral_const_mul,← integral_add (damp_integrable hi ha) (hm.const_mul _)]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  have := hs.1
  dsimp [main,distortion,damp,slope]
  field_simp
  ring

theorem endpoint_log (a : ℝ) : log (64+a^2) = log (1+a^2/64) + 2*log 8 := by
  have h : (64:ℝ)+a^2 = (1+a^2/64)*8^2 := by ring
  rw [h,log_mul (by positivity) (by norm_num),log_pow]
  norm_num

theorem exact_reduced (hq : q ∈ curve) (hj : 0 < J q) (ha : 0 < a) :
    reduced q a - R q =
      (remainder q a - tail q + enclosure q a) / (2*π)^2 := by
  have hs := Mid.sharp_area hq hj
  have hw := Mid.wide_area hq hj
  have hi := distortion_integrable hs hw hj
  rw [reduced,normalized,R_eq hs hw hj,green_integral q ha,decompose hi hj ha,
    main_integral ha,endpoint_log,one_div,log_inv,Rform,enclosure]
  field_simp
  ring

theorem bound (hq : q ∈ curve) (hj : 0 < J q) (ha : 0 < a) (hb : a ≤ 1) :
    |reduced q a - R q| ≤ (rate / (J q)^3) * a := by
  rw [exact_reduced hq hj ha,abs_div,abs_of_pos (by positivity : 0 < (2*π)^2)]
  have ht := remainder_bound (Mid.sharp_area hq hj) (Mid.wide_area hq hj) hj ha
  have he := (enclosure_bound hj a).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show a^2 ≤ a by nlinarith) cap_pos.le) (by positivity))
  refine (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ht he))
    (by positivity : 0 ≤ (2*π)^2)).trans ?_
  unfold rate
  exact le_of_eq (by ring)

theorem limit (hq : q ∈ curve) (hj : 0 < J q) : Tendsto (reduced q) (𝓝[>] 0) (𝓝 (R q)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun a => rate / (J q)^3 * a)
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds zero_lt_one)] with a ha hb
    exact (Real.norm_eq_abs _).trans_le (bound hq hj ha (le_of_lt hb))
  simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
    (tendsto_id.const_mul (rate / (J q)^3) : Tendsto _ (𝓝 (0:ℝ)) _))

end Melt
end Moat
