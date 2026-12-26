module

public import Moat.BrambleRate
public import Moat.LupinChoose
public import Moat.GaugeLimit

/-! # Removing the directional and radial cutoffs in the contact bound
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bramble
variable {τ p ε x s ξ : ℝ}
local notation "𝙘" => (Contour.contactD*Contour.phaseI^2)
local notation "𝓵" => 𝓝[>] (0:ℝ)
set_option maxHeartbeats 800000
def front (τ : ℝ) := (1+τ)/2*((1+τ)*(𝙘/8))

theorem radial_zero : Tendsto (fun p => radialCost p 0) 𝓵 (𝓝 𝙘) := by
  have h₁ : Tendsto (fun p : ℝ => p^6) 𝓵 (𝓝 0) := by
    simpa using (tendsto_nhds_of_tendsto_nhdsWithin
      (show Tendsto (fun p : ℝ => p) 𝓵 𝓵 from tendsto_id)).pow 6
  have h₂ : Tendsto (fun p : ℝ => 1/p) 𝓵 atTop := by
    simpa only [one_div] using (tendsto_inv_nhdsGT_zero : Tendsto (fun p : ℝ => p⁻¹) 𝓵 atTop)
  have hh := Gauge.error_zero (X:=fun _ : ℝ => 0) tendsto_const_nhds h₁ h₂ Gauge.contact_chart.1
  simpa only [radialCost,add_zero] using hh.const_add 𝙘

theorem at_zero (τ : ℝ) :
    Tendsto (fun p => rate τ p 0 0 0) 𝓵 (𝓝 (front τ)) := by
  have hh := ((Loam.vanishes.const_mul 64).add
    ((radial_zero.div_const 8).const_mul (1+τ))).const_mul ((1+τ)/2)
  simpa [rate,Cactus.factor,sourceCost,front] using hh

theorem choose (hξ : 0 < ξ) :
    ∃ τ p ε : ℝ, 0 < τ ∧ 0 < p ∧ p ≤ 1/2 ∧ 0 < ε ∧ ε ≤ 1 ∧
      ∀ᶠ x in 𝓝 (0:ℝ), ∀ s, 0 ≤ s → s ≤ x → rate τ p ε x s ≤ 𝙘/16 + ξ := by
  have hc : 0 < 𝙘/16 + ξ := by have := Contour.contactD_pos;positivity
  have hf : front 0 < 𝙘/16 + ξ := by unfold front; linarith only [hξ]
  obtain ⟨τ,hτ,_,ht⟩ := Lupin.smaller (f:=front) (by unfold front;fun_prop) zero_lt_one hf
  obtain ⟨p,hp,hp',hr⟩ := (show ∀ᶠ p in 𝓵, 0 < p ∧ p ≤ 1/2 ∧
      rate τ p 0 0 0 < 𝙘/16 + ξ from by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),(at_zero τ).eventually (gt_mem_nhds ht)]
      with p hp hp' hr using ⟨hp,le_of_lt hp',hr⟩).exists
  have he : Continuous (fun e => rate τ p e 0 0) := by unfold rate sourceCost;fun_prop
  obtain ⟨ε,he,he',hs⟩ := Lupin.smaller he zero_lt_one hr
  refine ⟨τ,p,ε,hτ,hp,hp',he,he',?_⟩
  have hh : Continuous (fun x => rate τ p ε x x) := by
    unfold rate Cactus.factor sourceCost radialCost
    fun_prop
  filter_upwards [(hh.tendsto 0).eventually (gt_mem_nhds hs)] with x hx
  intro s h₀ h₁
  by_cases ha : 0 ≤ sourceCost τ p ε x
  · refine le_trans ?_ (le_of_lt hx)
    unfold rate Cactus.factor
    gcongr
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos
    (by unfold Cactus.factor;positivity) (le_of_not_ge ha)) hc.le

end Bramble
end Moat
