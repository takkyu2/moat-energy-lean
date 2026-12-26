module

public import Moat.ChestnutClock
public import Moat.ChestnutBox
public import Moat.PecanChoose

/-! # Pass to canonical energy with the signed trimer price
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Chestnut
open Contour Dilute Ruler Canopy
variable {a ξ τ ε d q K K' ρ : ℝ} {u : Repulsion}
local notation "𝑰" => Contour.phaseI
local notation "𝓵" => 𝓝[>] (0:ℝ)
local notation "𝑷" => Truncated.parameter u
set_option exponentiation.threshold 6000
set_option maxHeartbeats 2900000
variable {φ : Momentum → ℝ}

theorem canonical (u : Repulsion) (hφ : LZ.Profile φ) (ha : 0 < a) (hu : Truncated.parameter u ≤ a)
    (hξ : 0 < ξ) (hk : K < Chestnut.level (Lilac.addition a ξ) (Pecan.limit φ+ξ)) :
    ∀ᶠ ρ in 𝓵, Jade.bound K (X ρ) (Y ρ) ≤ reduced u ρ := by
  let K' := max (constantTerm u) K + 1
  have hc : constantTerm u < K' :=
    (le_max_left ..).trans_lt (lt_add_of_pos_right _ one_pos)
  have hk' : K ≤ K' := (le_max_right ..).trans (le_add_of_nonneg_right one_pos.le)
  obtain ⟨C,hC⟩ := Offset.tame hφ
  have hC₀ := zero_lt_one.trans_le hC.one
  obtain ⟨τ,q,d,ε,hτ,hq,hq',hd,he,he',he₀,hr,hs⟩ := Pecan.choose hφ hξ hC.one a
  obtain ⟨t,ht,ht',h₁,h₂,h₃,h₄⟩ := Chestnut.choose (1/q^6) he
  have hW := Onyx.canonical u hc ht ht'
  have hJ := Pecan.settle hr hs Canopy.zero Acorn.drift width (shift hC₀) Chestnut.angle
  filter_upwards [Dilute.small,hW,infinity.eventually (Jade.data u K' ht),
    Acorn.narrow.eventually Drift.eventually_small,hJ,
    infinity.eventually (spans_eventually hq),infinity.eventually (spans_eventually hξ),
    infinity.eventually (ample_eventually ha),infinity.eventually (spans_eventually hC₀),
    infinity.eventually (spans_eventually he),infinity.eventually (eventually_ge_atTop (1/q^6)),
    Acorn.times.eventually (ge_mem_nhds hξ),infinity.eventually (Chestnut.limit hk)]
    with ρ hρ hW' hdata hx hJ' hy hξ' ha' hyC hye hyq hm hcut
  obtain ⟨hl,hy₀,hc',_,hu',he₁,_⟩ := hdata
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
  exact boxes s (dvd_mul_right 4 j) hx h₀ ha.le hq hq' hy hτ hd he.le he' hφ hC hyC he₀
    hJ'.1 hJ'.2 ha' hξ hξ' (by change log (1/W ρ) ≤ _;linarith only [hm]) hcut hN hu hk' hc'
    hu' hy₀ ht ht' he₁ hyq hye h₁ h₂ h₃ h₄ hh

end Chestnut
end Moat
