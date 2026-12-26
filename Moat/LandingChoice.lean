module

public import Moat.Landing

/-! # Elimination of every auxiliary constant in the finite band estimate
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Landing
open Moat.Chords Moat.Cloud Moat.Across Moat.Spectral
open Moat.Dual Moat.Aperture Moat.Record Moat.Side Moat.Ascent Moat.Crest
variable {L N j n : ℕ} [NeZero L] {ψ : Wave (Site L)}
    {x z C H M R B δ d h t r θ τ α b a m ε ξ u v w A K μ : ℝ}
local notation "𝑉" => volume L
local notation "𝑆" => (x^4*volume L)
local notation "𝑨" => angular M x z
local notation "𝒆" => angular δ x z
local notation "𝒉" => depth H x z
local notation "𝒘" => Ascent.width x z
local notation "𝒓" => (R*x^2*z^2)


open Moat.LakeTip Moat.Contour
variable {C₀ R₀ R₁ R₂ B₀ γ κ ρ ρ₀ τ₀ Λ D F β β₀ c g η : ℝ}
    {I : Type} [Fintype I] [Nonempty I]

open Moat.Harbor Moat.Axial
local notation "𝒗" => (K*x^2*z^2)
local notation "𝑟" => (R₂*x^2*z^2)
local notation "𝒔" => (R*x^2*z^2)
local notation "𝒖" => (Λ*Ascent.width x z)
local notation "𝒕" => (√α*Ascent.width x z)
local notation "𝑋" => (x*z)
local notation "𝑩" => (B₀*Ascent.width x z)
local notation "𝒊" => (Ascent.inner x z)

open Moat.Inlet

theorem choose (hh : 0 < C₀) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hD : D < 1/phaseI) :
    ∃ ε, 0 < ε ∧ ε ≤ 1/2 ∧ ∀ᶠ z : ℝ in atTop, ∀ x, Zone x z → ∀ᶠ L : ℕ in atTop,
      ∀ [NeZero L] {N : ℕ} {ψ : Wave (Site L)}, State .hard N ψ →
      (1-ε)*x^4*volume L ≤ N → (N:ℝ) ≤ (1+ε)*x^4*volume L →
      kinetic ψ ≤ C₀^2*(x^10/z^2)*volume L →
      D*(x^10/z^2)*volume L ≤ Truncated.band (γ^2) ψ := by
  obtain ⟨d,ξ,c,ε,a,hd,hd',hξ,hξ',hc,hε,hε',ha,hfit,hsmall⟩ := Harbor.fit C₀ hD
  obtain ⟨n,hn,hn'⟩ := Harbor.count hξ
  let B := Reed.price (32*n)
  have hB₂ : 0 ≤ B := by unfold B Reed.price;positivity
  obtain ⟨β,m,b,hβ,hf₂,hm,hm',hb,hsm⟩ := Harbor.loss B hε
  let F := 3+2*C₀
  have hF : 3 ≤ F := by unfold F;linarith
  have hF' : 2*C₀^2 ≤ F^2 := by unfold F;nlinarith
  obtain ⟨μ,hμ,hμ'⟩ := Harbor.margin (4*10^165*Dew.factor (Fin 7) d b B (2/m)*F) ha
  obtain ⟨t,ht,ht'⟩ := Harbor.margin (10^65) ha
  obtain ⟨M,K,hM,hM',hK,hK',hμ₁⟩ := Harbor.radii C₀ ht hμ
  let R₂ := 100*(32*n)*K
  have hk : 0 < K := by linarith
  have hn₀ : 0 < n := hn
  have hr : 0 < R₂ := by unfold R₂;positivity
  obtain ⟨α,hα,hα',hμ₂,hμ₃,hf₁⟩ := Harbor.angle (Fin 7) d K R₂ m hε hμ
  obtain ⟨C,hC,hC₁,hC₂,hC₃,hC₄,hC₅,hC₆,hC₇⟩ := Harbor.majorant (Fin 7) d ξ c α C₀
  obtain ⟨B₀,Λ,R₁,hB,hu,hΛ,h₁,hR₁,hcut⟩ := Harbor.cut C₀ hC ha ht hr
  obtain ⟨β₀,R,hβ₀,hκ,hκ',hR',hR⟩ := Harbor.focal (Fin 7) hd hε h₁
    ((zero_lt_one.trans_le hB).trans_le hΛ)
  exact ⟨ε,hε,hε',fixed hα hα' hc hd hd' hC hC₁ hC₂ hC₃ hC₄ hC₅ hh hC₆ hC₇
    hR₁ hκ hκ' hR' hξ hξ' hγ hγ' ha hsmall hB hΛ hcut hβ hm hm' hε hε'
    hβ₀ hR hB₂ hsm hb hfit hn hn' rfl rfl ht ht' hM hM' hK hK' hu hF hF'
    hμ hμ' hμ₁ hμ₂ hμ₃ hf₁ hf₂⟩

end Landing
end Moat
