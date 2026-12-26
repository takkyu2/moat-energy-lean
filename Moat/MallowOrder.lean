module

public import Moat.MallowLimit

/-! # Selecting the Young parameter and the common arc cutoff before fixing the signal precision
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Mallow
open LZ
variable {φ : Momentum → ℝ} {β : Transfer.Point → ℝ}
    {D R a a₀ τ p d ε x h w ν μ δ₀ τ₀ y r κ η : ℝ}
set_option exponentiation.threshold 5000
set_option maxHeartbeats 3000000

theorem pick (hφ : Profile φ) (hβ : Transfer.Admissible β) (hκ : 0 < κ)
    (hD : 1 ≤ D) (R a a₀ : ℝ) :
    ∃ τ p, 0 < τ ∧ 0 < p ∧ p ≤ 1/2 ∧ 16*R ≤ 1/p ∧ p^6 ≤ 1/(2*D) ∧
      rate D R a τ p 0 < κ ∧
      fee φ β D R τ p 0 0 0 0 a 0 0 0 0 0 a₀ 0 1 < limit φ β+κ := by
  have ha : Tendsto (first D R a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hh : Continuous (first D R a) := by unfold first Pecan.first Cotton.front;fun_prop
    simpa [first,Pecan.first,Cotton.front] using
      (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have hb : Tendsto (second D a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hh : Continuous (second D a) := by
      unfold second Pecan.second residual Cotton.front;fun_prop
    simpa [second,Pecan.second,residual,Cotton.front] using
      (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  obtain ⟨τ,hτ,h₁,h₂⟩ := (show ∀ᶠ τ in 𝓝[>] (0:ℝ),
      0 < τ ∧ first D R a τ < κ ∧ second D a τ < κ from
    (show ∀ᶠ τ in 𝓝[>] (0:ℝ), 0 < τ from self_mem_nhdsWithin).and
      ((ha.eventually (gt_mem_nhds hκ)).and
      (hb.eventually (gt_mem_nhds hκ)))).exists
  have hd : 0 < D := by linarith
  have h₃ : Tendsto (fun p : ℝ => p^6) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhds_of_tendsto_nhdsWithin
      (show Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝[>] 0) from tendsto_id)).pow 6
  have hh : ∀ᶠ p in 𝓝[>] (0:ℝ), 0 < p ∧ p ≤ 1/2 ∧ 16*R ≤ 1/p ∧ p^6 ≤ 1/(2*D) ∧
      rate D R a τ p 0 < κ ∧
      fee φ β D R τ p 0 0 0 0 a 0 0 0 0 0 a₀ 0 1 < limit φ β+κ := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),(rate_zero D R a τ).eventually (gt_mem_nhds h₁),
      (fee_zero hφ hβ D R τ a a₀).eventually (gt_mem_nhds (add_lt_add_right h₂ (limit φ β))),
      tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop (16*R)),
      h₃.eventually (gt_mem_nhds (by positivity : 0 < 1/(2*D)))]
      with p hp hp' hg hf hm hn using ⟨hp,le_of_lt hp',by simpa only [one_div] using hm,
        le_of_lt hn,hg,hf⟩
  obtain ⟨p,hp⟩ := hh.exists
  exact ⟨τ,p,hτ,hp⟩

end Mallow
end Moat
