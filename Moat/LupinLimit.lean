module

public import Moat.LupinPrice

/-! # Successive limits of the bare triple error terms
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Lupin
open LZ
variable {η τ p d ε x r : ℝ}
set_option exponentiation.threshold 2000
set_option maxHeartbeats 750000

def limit := (B₁ + Transfer.charge 0 0)/4

theorem side_cont (τ p d : ℝ) :
    Continuous (fun a : ℝ × ℝ × ℝ => side τ p d a.1 a.2.1 a.2.2) := by
  unfold side signed base fee Cove.factor Dune.defect
  fun_prop

theorem at_zero (τ p d : ℝ) :
    side τ p d 0 0 0 = limit + Cress.deficit p LZ.first/8 +
      d*Flax.ceiling p (Balsa.bound p)*(4/p) := by
  simp [side,signed,base,fee,Cove.factor,Dune.defect,limit]
  ring

theorem pick_p (hη : 0 < η) :
    ∃ τ p, 0 < τ ∧ 0 < p ∧ p ≤ 1/2 ∧ rate τ p ≤ η ∧
      limit+Cress.deficit p LZ.first/8 < limit+η := by
  have ha : Tendsto (fun t : ℝ => 4*t*Mica.extra) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0)
      from nhdsWithin_le_nhds).const_mul 4).mul_const Mica.extra
  obtain ⟨τ,hτ,hτ'⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and (ha.eventually (gt_mem_nhds hη))).exists
  have hr : Tendsto (fun p => rate τ p) (𝓝[>] 0) (𝓝 (4*τ*Mica.extra)) := by
    simpa [rate] using (Loam.vanishes.const_mul (3+2/τ+4*τ)).const_add (4*τ*Mica.extra)
  have hd : Tendsto (fun p => limit+Cress.deficit p LZ.first/8) (𝓝[>] 0) (𝓝 limit) := by
    simpa using (Cress.error_zero.div_const 8).const_add limit
  obtain ⟨p,hp,hp',hr',hd'⟩ := (show ∀ᶠ p in 𝓝[>] (0:ℝ), 0 < p ∧ p ≤ 1/2 ∧ rate τ p ≤ η ∧
      limit+Cress.deficit p LZ.first/8 < limit+η from by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),hr.eventually (gt_mem_nhds hτ'),
      hd.eventually (gt_mem_nhds (lt_add_of_pos_right limit hη))] with p hp hp' hr' hd'
    exact ⟨hp,le_of_lt hp',le_of_lt hr',hd'⟩).exists
  exact ⟨τ,p,hτ,hp,hp',hr',hd'⟩

end Lupin
end Moat
