module

public import Moat.CarawayBox
public import Moat.FloretCanonical
public import Moat.ChestnutCanonical

/-! # Pass to the canonical limit on grids supporting both corrections
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Caraway

open Contour Dilute Ruler Canopy
variable {a ξ τ ε d q K K' ρ C R δ t : ℝ} {u : Repulsion} {φ : Momentum → ℝ}
    {β : Transfer.Point → ℝ}
local notation "𝑰" => Contour.phaseI
local notation "𝓵" => 𝓝[>] (0:ℝ)
local notation "𝑷" => Truncated.parameter u
set_option exponentiation.threshold 6000
set_option maxHeartbeats 3000000

theorem canonical (u : Repulsion) (hφ : LZ.Profile φ) (hβ : Transfer.Admissible β) (ha : 0 < a)
    (hu : Truncated.parameter u ≤ a) (ha₀ : a ≤ Ruler.comparison u)
    (hξ : 0 < ξ) (hξ₀ : ξ ≤ 1)
    (hk : K < Chestnut.level (Lilac.addition a ξ) (Mallow.limit φ β+ξ)) :
    ∀ᶠ ρ in 𝓵, Jade.bound K (X ρ) (Y ρ) ≤ reduced u ρ := by
  let K' := max (constantTerm u) K + 1
  have hc : constantTerm u < K' :=
    (le_max_left ..).trans_lt (lt_add_of_pos_right _ one_pos)
  have hk' : K ≤ K' := (le_max_right ..).trans (le_add_of_nonneg_right one_pos.le)
  obtain ⟨C,R,δ,hC,hb,hR,hδ,-,hW⟩ := Floret.canonical u hc hξ ha.le ha₀ hφ hβ
  have hC₀ := hb.pos
  have hR₀ : 0 < R := by linarith only [hC₀,hR]
  obtain ⟨_,p,-,hp,hp',hp₂,hp₁,-,-⟩ := Mallow.pick hφ hβ hξ hC.one R a a
  filter_upwards [Dilute.small,hW,infinity.eventually (eventually_ge_atTop (10^200:ℝ)),
    Acorn.narrow.eventually Drift.eventually_small,
    infinity.eventually (spans_eventually hp),infinity.eventually (spans_eventually hξ),
    infinity.eventually (ample_eventually ha),infinity.eventually (spans_eventually hC₀),
    infinity.eventually (spans_eventually hR₀),infinity.eventually (spans_eventually hδ),
    infinity.eventually (eventually_ge_atTop (2*Hawthorn.cost C R δ 1)),
    infinity.eventually (eventually_ge_atTop (2*Marigold.cost C p δ)),
    Acorn.times.eventually (ge_mem_nhds hξ),infinity.eventually (Chestnut.limit hk)]
    with ρ hρ hW' hl hx hy hξ' ha' hyC hyR hyδ hb₀ hm₀ hm hcut
  have hlog : 1 < ell (X ρ^1600) := by rw [Canopy.root hρ.1];exact hρ.2.2
  have hsq : Y ρ^2 = twiceLog (X ρ^1600) := by
    rw [Canopy.root hρ.1];exact sq_sqrt (twice_pos hρ.2.2).le
  have h₀ := (separated (Canopy.positive ρ) hl hlog hsq).2
  let L : ℕ → ℕ := fun j => 4*j
  let M := fun j => Crush.above ρ (L j)
  have hL : Tendsto L atTop atTop :=
    tendsto_atTop_mono (fun j => show j ≤ 4*j by omega) tendsto_id
  have hM : Tendsto (fun j => density (L j) (M j)) atTop (𝓝 ρ) :=
    (Crush.above_limit hρ.1).comp hL
  refine ge_of_tendsto (reduced_bulk u hρ.1 hρ.2.1 L M hL hM) ?_
  filter_upwards [hW' L M hL hM] with j hj
  obtain ⟨hj,hN,_,hrep⟩ := hj
  have : NeZero (L j) := ⟨hj.ne'⟩
  obtain ⟨s,hh⟩ := hrep (dvd_mul_right 4 j)
  exact boxes s (dvd_mul_right 4 j) hb hx hyC hyR hR hC hyδ hp hp' hp₁ hp₂ hy ha.le ha'
    h₀ hξ hξ' (by change log (1/W ρ) ≤ _;linarith only [hm])
    (by change log (1/W ρ) ≤ _;linarith only [hm,hξ₀]) hb₀ hm₀ hcut hN hu hk' hh

end Caraway
end Moat
