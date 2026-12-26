module

public import Moat.PecanLimit

/-! # A joint choice of angular and Young tolerances
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Pecan
open LZ
variable {φ : Momentum → ℝ} {D τ p d ε r a ν κ x η : ℝ}
set_option exponentiation.threshold 5000
set_option maxHeartbeats 1200000

theorem pick (hφ : Profile φ) (hκ : 0 < κ) (D a : ℝ) :
    ∃ τ p, 0 < τ ∧ 0 < p ∧ p ≤ 1/2 ∧ rate D τ p 0 < κ ∧
      side φ D τ p 0 0 0 0 a 0 0 0 < limit φ+κ := by
  have ha : Tendsto (first D) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hh : Continuous (first D) := by unfold first;fun_prop
    simpa [first] using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have hb : Tendsto (second D) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hh : Continuous (second D) := by unfold second;fun_prop
    simpa [second] using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  obtain ⟨τ,hτ,h₁,h₂⟩ := (show ∀ᶠ τ in 𝓝[>] (0:ℝ),
      0 < τ ∧ first D τ < κ ∧ second D τ < κ from
    (show ∀ᶠ τ in 𝓝[>] (0:ℝ), 0 < τ from self_mem_nhdsWithin).and ((ha.eventually (gt_mem_nhds hκ)).and
      (hb.eventually (gt_mem_nhds hκ)))).exists
  have hh : ∀ᶠ p in 𝓝[>] (0:ℝ), 0 < p ∧ p ≤ 1/2 ∧ rate D τ p 0 < κ ∧
      side φ D τ p 0 0 0 0 a 0 0 0 < limit φ+κ := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),(rate_zero D τ).eventually (gt_mem_nhds h₁),
      (side_zero hφ D τ a).eventually (gt_mem_nhds (add_lt_add_right h₂ (limit φ)))]
      with p hp hp' h₃ h₄ using ⟨hp,le_of_lt hp',h₃,h₄⟩
  obtain ⟨p,hp⟩ := hh.exists
  exact ⟨τ,p,hτ,hp⟩

end Pecan
end Moat
