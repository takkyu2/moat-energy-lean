module

public import Moat.FloretSupply
public import Moat.FloretSignal

/-! # Physical trimer and quartet bounds for all canonical near-minimizers
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Floret
open Contour Dilute Ruler Canopy
variable {a ξ τ ε d q K K' ρ C R δ t : ℝ} {u : Repulsion} {φ : Momentum → ℝ}
    {β : Transfer.Point → ℝ}
local notation "𝑰" => Contour.phaseI
local notation "𝓵" => 𝓝[>] (0:ℝ)
local notation "𝑷" => Truncated.parameter u
set_option exponentiation.threshold 6000
set_option maxHeartbeats 3000000
theorem stretch : Tendsto (fun ρ => 1+Y ρ^(-8:ℤ)) 𝓵 (𝓝 1) := by
  simpa only [add_zero,zpow_neg,zpow_ofNat,Pi.inv_apply,inv_pow,zero_pow (by decide : 8 ≠ 0)] using
    (infinity.inv_tendsto_atTop.pow 8).const_add 1

theorem canonical (u : Repulsion) (hk : constantTerm u < K') (hξ : 0 < ξ)
    (ha : 0 ≤ a) (ha₀ : a ≤ Ruler.comparison u)
    (hφ : LZ.Profile φ) (hβ : Transfer.Admissible β) :
    ∃ C R δ : ℝ, Offset.Tame C φ ∧ Dill.Tame C β ∧ 64*C ≤ R ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ᶠ ρ in 𝓵, ∀ L M : ℕ → ℕ, Tendsto L atTop atTop →
      Tendsto (fun j => density (L j) (M j)) atTop (𝓝 ρ) →
      ∀ᶠ j in atTop, 0 < L j ∧ M j ≤ (L j)^2 ∧
        box u (L j) (M j) < Jade.bound K' (X ρ) (Y ρ) ∧
        ∀ [NeZero (L j)], 4 ∣ L j → ∃ s : Base (L j) (X ρ) (Y ρ),
          available u (M j) s K' C R δ a ξ φ β := by
  obtain ⟨C,hC,hb⟩ := common hφ hβ
  let R := 64*C
  have hR : 64*C ≤ R := le_rfl
  have hC₀ := hb.pos
  have hR₀ : 0 < R := by unfold R; positivity
  obtain ⟨τ,q,d,ε,δ,hτ,hq,hq',hp₂,hp₁,hd,he,he',he₀,hδ,hδ',hr,hs⟩ :=
    Mallow.choose hφ hβ hξ hC.one R a (Ruler.comparison u)
  obtain ⟨t,⟨ht,ht',h₁,h₂,h₃,h₄⟩,hm,hs'⟩ := ((signal (1/q^6) he).and hs).exists
  have hW := Onyx.canonical u hk ht ht'
  have hJ := Mallow.settle hr hs' Canopy.zero Acorn.drift Chestnut.width
    (Chestnut.shift hC₀) Chestnut.angle infinity stretch
  refine ⟨C,R,δ,hC,hb,hR,hδ,hδ',?_⟩
  filter_upwards [Dilute.small,hW,infinity.eventually (Jade.data u K' ht),
    Acorn.narrow.eventually Drift.eventually_small,hJ,
    infinity.eventually (spans_eventually hq),infinity.eventually (spans_eventually hδ),
    infinity.eventually (spans_eventually hR₀),infinity.eventually (spans_eventually hC₀),
    infinity.eventually (spans_eventually he),infinity.eventually (eventually_ge_atTop (1/q^6)),
    Acorn.times.eventually (ge_mem_nhds zero_lt_one),infinity.eventually (fine u K' ht)]
    with ρ hρ hW' hdata hx hJ' hy hyδ hyR hyC hye hyq ho hf
  obtain ⟨hl,hy₀,hc',_,hu',_,_⟩ := hdata
  have hlog : 1 < ell (X ρ^1600) := by rw [Canopy.root hρ.1];exact hρ.2.2
  have hsq : Y ρ^2 = twiceLog (X ρ^1600) := by
    rw [Canopy.root hρ.1];exact sq_sqrt (twice_pos hρ.2.2).le
  have h₀ := (separated (Canopy.positive ρ) hl hlog hsq).2
  intro L M hL hM
  filter_upwards [hW' L M hL hM] with j hj
  obtain ⟨hj,hN,hb₀,hrep⟩ := hj
  refine ⟨hj,hN,hb₀,?_⟩
  intro _ hL₀
  obtain ⟨s,n,hn,θ,p,c,pg,pw,hO,hcomp⟩ := hrep
  refine ⟨s,n,hn,θ,p,c,pg,pw,?_,?_⟩
  · exact supply c hn pg pw hL₀ hx h₀ ha hq hq' hy hτ hd he.le he' hφ hC hyC he₀
      hβ hb hR hyR hp₁ hp₂ hyδ hδ' hm hJ'.1 hJ'.2 ha₀
      (by change log (1/W ρ) ≤ _;linarith only [ho]) hc' hu' hy₀ ht ht' hf.1 hf.2.1
      hf.2.2 hyq hye h₁ h₂ h₃ h₄ hO
  intro ψ hψ hcost
  obtain ⟨m,hm,f,hf,hp,hg,hk,_⟩ := hcomp ψ hψ hcost
  exact ⟨m,hm,f,hf,hp,hg,hk⟩

end Floret
end Moat
