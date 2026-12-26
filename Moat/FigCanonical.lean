module

public import Moat.FigSupply
public import Moat.FloretCanonical

/-! # Canonical boxes with sharp contact and no cutoff on the original occupation
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Fig
open Contour Dilute Ruler Canopy
variable {a ξ τ ε d q K K' ρ C R δ t : ℝ} {u : Repulsion} {φ : Momentum → ℝ}
    {β : Transfer.Point → ℝ}
local notation "𝑰" => Contour.phaseI
local notation "𝓵" => 𝓝[>] (0:ℝ)
local notation "𝑷" => Truncated.parameter u
set_option exponentiation.threshold 6000
set_option maxHeartbeats 3000000
variable {b μ : ℝ}

theorem canonical (u : Repulsion) (hk : constantTerm u < K') (hξ : 0 < ξ)
    (ha : 0 ≤ a) (ha₀ : a ≤ Ruler.comparison u)
    (hp₀ : 0 < Truncated.parameter u) (hb₀ : (Truncated.parameter u)⁻¹ ≤ b) (hm₀ : 0 < μ) (hu₀ : b+μ ≤ u.strength/2)
    (hφ : LZ.Profile φ) (hβ : Transfer.Admissible β) :
    ∃ C R δ : ℝ, Offset.Tame C φ ∧ Dill.Tame C β ∧ 64*C ≤ R ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ᶠ ρ in 𝓵, ∀ L M : ℕ → ℕ, Tendsto L atTop atTop →
      Tendsto (fun j => density (L j) (M j)) atTop (𝓝 ρ) →
      ∀ᶠ j in atTop, 0 < L j ∧ M j ≤ (L j)^2 ∧
        box u (L j) (M j) < Jade.bound K' (X ρ) (Y ρ) ∧
        ∀ [NeZero (L j)], 4 ∣ L j → ∃ s : Base (L j) (X ρ) (Y ρ),
          available u (M j) s K' C R δ a ξ b φ β := by
  obtain ⟨C,hC,hb⟩ := Floret.common hφ hβ
  let R := 64*C
  have hR : 64*C ≤ R := le_rfl
  have hC₀ := hb.pos
  have hR₀ : 0 < R := by unfold R; positivity
  obtain ⟨τ,q,d,ε,δ,hτ,hq,hq',hp₂,hp₁,hd,he,he',he₀,hδ,hδ',hr,hs⟩ :=
    Yucca.choose hφ hβ hξ hC.one R a (Ruler.comparison u)
  obtain ⟨τ₁,q₁,ε₁,hτ₁,hQ,hQ',hε₁,hε₂,hξ₁⟩ := Bramble.choose hξ
  obtain ⟨t,⟨ht,ht',h₁,h₂,h₃,h₄⟩,⟨_,_,h₁₁,h₁₂,h₁₃,_⟩,hm,hu,hs'⟩ :=
    ((Floret.signal (1/q^6) he).and ((Floret.signal (1/q₁^6) hε₁).and hs)).exists
  have hU := Yucca.settle hξ hu Chestnut.width infinity
  have hm₁ : Tendsto (fun ρ => 1/Y ρ) 𝓵 (𝓝 0) :=
    tendsto_const_nhds.div_atTop infinity
  have hW := Onyx.canonical u hk ht ht'
  have hJ := Mallow.settle hr hs' Canopy.zero Acorn.drift Chestnut.width
    (Chestnut.shift hC₀) Chestnut.angle infinity Floret.stretch
  refine ⟨C,R,δ,hC,hb,hR,hδ,hδ',?_⟩
  filter_upwards [Dilute.small,hW,infinity.eventually (Jade.data u K' ht),
    Acorn.narrow.eventually Drift.eventually_small,hJ,
    infinity.eventually (spans_eventually hq),infinity.eventually (spans_eventually hδ),
    infinity.eventually (spans_eventually hR₀),infinity.eventually (spans_eventually hC₀),
    infinity.eventually (spans_eventually he),infinity.eventually (eventually_ge_atTop (1/q^6)),
    Acorn.times.eventually (ge_mem_nhds zero_lt_one),infinity.eventually (Floret.fine u K' ht),
    hU,Canopy.zero.eventually hξ₁,infinity.eventually (spans_eventually hQ),
    infinity.eventually (eventually_ge_atTop (1/q₁^6)),hm₁.eventually_le_const hm₀]
    with ρ hρ hW' hdata hx hJ' hy hyδ hyR hyC hye hyq ho hf h₅ hξ₀ hyQ hQ₁ hμ
  obtain ⟨hl,hy₀,hc',_,hu',_,_⟩ := hdata
  have hlog : 1 < ell (X ρ^1600) := by rw [Canopy.root hρ.1];exact hρ.2.2
  have hsq : Y ρ^2 = twiceLog (X ρ^1600) := by
    rw [Canopy.root hρ.1];exact sq_sqrt (twice_pos hρ.2.2).le
  have h₀ := (separated (Canopy.positive ρ) hl hlog hsq).2
  intro L M hL hM
  have hy' : 0 < Y ρ := sqrt_pos.mpr (twice_pos hρ.2.2)
  have h₆ : 0 < Y ρ^(-8:ℤ) := by positivity
  have hl₁ : (1-Y ρ^(-8:ℤ)/2)*X ρ^1600 < ρ := by
    rw [Canopy.root hρ.1]
    nlinarith only [mul_pos h₆ hρ.1]
  have hl₂ : ρ < (1+Y ρ^(-8:ℤ))*X ρ^1600 := by
    rw [Canopy.root hρ.1]
    nlinarith only [mul_pos h₆ hρ.1]
  filter_upwards [hW' L M hL hM,hM.eventually_const_lt hl₁,hM.eventually_lt_const hl₂]
    with j hj h₇ h₈
  obtain ⟨hj,hN,hbox,hrep⟩ := hj
  refine ⟨hj,hN,hbox,?_⟩
  intro _ hL₀
  obtain ⟨s,n,hn,θ,p,c,pg,pw,hO,_⟩ := hrep
  refine ⟨s,n,hn,θ,p,c,pg,pw,?_,?_⟩
  · exact supply c hn pg pw hL₀ hx h₀ ha hq hq' hy hτ hd he.le he' hφ hC hyC he₀
      hβ hb hR hyR hp₁ hp₂ hyδ hδ' hm hJ'.1 hJ'.2 ha₀
      (by change log (1/W ρ) ≤ _;linarith only [ho]) hc' hu' hy₀ ht ht' hf.1 hf.2.1
      hf.2.2 hyq hye h₁ h₂ h₃ h₄ hτ₁ hQ hQ' hyQ hε₁ hε₂ hξ₀ hQ₁ h₁₁ h₁₂ h₁₃ h₅ hO
  exact compress s hy₀ hc' hp₀ hb₀ hu₀ hμ h₇.le h₈.le

end Fig
end Moat
