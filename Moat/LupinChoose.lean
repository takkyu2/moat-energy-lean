module

public import Moat.LupinLimit

/-! # Joint choice for the principal and finite tolerances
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

theorem pick_d (τ p : ℝ) (hb : limit+Cress.deficit p LZ.first/8 < limit+η) :
    ∃ d, 0 < d ∧ side τ p d 0 0 0 < limit+η := by
  have hc : Continuous (fun d => side τ p d 0 0 0) := by
    simp_rw [at_zero]
    fun_prop
  have hd : side τ p 0 0 0 0 < limit+η := by simpa [at_zero] using hb
  exact ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
    ((hc.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually (gt_mem_nhds hd))).exists

theorem smaller {f : ℝ → ℝ} {b m : ℝ} (h : Continuous f)
    (hm : 0 < m) (hb : f 0 < b) : ∃ e, 0 < e ∧ e ≤ m ∧ f e < b := by
  have hh : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e ∧ e ≤ m ∧ f e < b := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hm),
      mem_nhdsWithin_of_mem_nhds ((h.tendsto 0).eventually (gt_mem_nhds hb))] with e he he' hc'
    exact ⟨he,le_of_lt he',hc'⟩
  exact hh.exists

theorem continuous_axis {f : ℝ → ℝ → ℝ → ℝ}
    (h : Continuous (fun a : ℝ × ℝ × ℝ => f a.1 a.2.1 a.2.2)) :
    Continuous (fun e => f e 0 0) :=
  h.comp (show Continuous (fun e : ℝ => (e,(0:ℝ),(0:ℝ))) by fun_prop)

theorem pick_ε (hp : 0 < p) (hs : side τ p d 0 0 0 < limit+η) :
    ∃ ε, 0 < ε ∧ ε ≤ p^6 ∧ side τ p d ε 0 0 < limit+η := by
  apply smaller (f:=fun e => side τ p d e 0 0) _ (pow_pos hp 6) hs
  exact continuous_axis (f := side τ p d) (side_cont τ p d)

theorem choose (hη : 0 < η) :
    ∃ τ p d ε : ℝ, 0 < τ ∧ 0 < p ∧ p ≤ 1/2 ∧ 0 < d ∧ 0 < ε ∧ ε ≤ p^6 ∧
      rate τ p ≤ η ∧ side τ p d ε 0 0 < limit+η := by
  obtain ⟨τ,p,hτ,hp,hp',hr,hb⟩ := pick_p hη
  obtain ⟨d,hd,hs⟩ := pick_d τ p hb
  obtain ⟨ε,he,he',hc'⟩ := pick_ε hp hs
  exact ⟨τ,p,d,ε,hτ,hp,hp',hd,he,he',hr,hc'⟩

theorem settle {ι : Type*} {l : Filter ι} {X R : ι → ℝ}
    (h : side τ p d ε 0 0 < limit+η) (hx : Tendsto X l (𝓝 0)) (hr : Tendsto R l (𝓝 0)) :
    ∀ᶠ i in l, side τ p d ε (X i) (R i) ≤ limit+η := by
  have hh := ((side_cont τ p d).tendsto (ε,0,0)).comp
    (tendsto_const_nhds.prodMk_nhds (hx.prodMk_nhds hr))
  exact (hh.eventually (gt_mem_nhds h)).mono fun _ hi => le_of_lt hi

end Lupin
end Moat
