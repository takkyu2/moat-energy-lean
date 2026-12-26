module

public import Moat.AcornClock
public import Moat.AcornBox

/-! # Take the canonical limit along squares of side divisible by four
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Acorn
open Contour Dilute Ruler Canopy
variable {a ξ τ ε d q K K' ρ : ℝ} {u : Repulsion}
local notation "𝑰" => Contour.phaseI
local notation "𝓵" => 𝓝[>] (0:ℝ)
local notation "𝑷" => Truncated.parameter u
set_option exponentiation.threshold 6000
set_option maxHeartbeats 1000000

theorem canonical (u : Repulsion) (ha : 0 < a) (hu : Truncated.parameter u ≤ a)
    (hξ : 0 < ξ) (hk : K < Acorn.level a ξ) :
    ∀ᶠ ρ in 𝓵, Jade.bound K (X ρ) (Y ρ) ≤ reduced u ρ := by
  let K' := max (constantTerm u) K + 1
  have hc : constantTerm u < K' :=
    (le_max_left ..).trans_lt (lt_add_of_pos_right _ one_pos)
  have hk' : K ≤ K' := (le_max_right ..).trans (le_add_of_nonneg_right one_pos.le)
  obtain ⟨τ,q,d,ε,hτ,hq,hq',hd,he,he',hr,hs⟩ := Lupin.choose hξ
  obtain ⟨t,ht,_,hW⟩ := Wren.canonical u hc (show 0 < 1/q^6 by positivity) he
  filter_upwards [Dilute.small,hW,infinity.eventually (Jade.data u K' ht),
    Acorn.narrow.eventually Drift.eventually_small,
    Lupin.settle hs Canopy.zero drift,infinity.eventually (spans_eventually hq),
    infinity.eventually (spans_eventually hξ),infinity.eventually (ample_eventually ha),
    times.eventually (ge_mem_nhds hξ),infinity.eventually (Acorn.limit hk)]
    with ρ hρ hW' hdata hx hs' hy hξ' ha' hm hcut
  obtain ⟨hl,_,hc',_,hu',_⟩ := hdata
  have hlog : 1 < ell (X ρ^1600) := by rw [Canopy.root hρ.1];exact hρ.2.2
  have hsq : Y ρ^2 = twiceLog (X ρ^1600) := by
    rw [Canopy.root hρ.1];exact sq_sqrt (twice_pos hρ.2.2).le
  have h₀ := (separated (Canopy.positive ρ) hl hlog hsq).2
  let R : ℕ → ℕ := fun j => 4*j
  let M := fun j => Crush.above ρ (R j)
  have hR : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun j => show j ≤ 4*j by omega) tendsto_id
  have hM : Tendsto (fun j => density (R j) (M j)) atTop (𝓝 ρ) :=
    (Crush.above_limit hρ.1).comp hR
  refine ge_of_tendsto (reduced_bulk u hρ.1 hρ.2.1 R M hR hM) ?_
  filter_upwards [hW' R M hR hM] with j hj
  obtain ⟨hj,hN,_,hrep⟩ := hj
  have : NeZero (R j) := ⟨hj.ne'⟩
  obtain ⟨s,hh⟩ := hrep
  exact boxes s (dvd_mul_right 4 j) hx h₀ ha.le hq hq' hy hτ hd he.le he' hr
    hs' ha' hξ hξ' (by change log (1/W ρ) ≤ _;linarith only [hm]) hcut hN hu hk' hc' hu' hh

end Acorn
end Moat
