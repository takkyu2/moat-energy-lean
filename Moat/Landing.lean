module

public import Moat.InletFee

/-! # The lower bound on the band with all length scales realized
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

set_option maxHeartbeats 2300000 in
theorem fixed (hα : 0 < α) (hα' : α ≤ 1/32) (hc : 1 < c) (hd : 1 < d) (hd' : d ≤ 2)
    (hC : 4 ≤ C) (hC₁ : (1+ξ)*π ≤ C) (hC₂ : c/(2*π*α) ≤ C)
    (hC₃ : Tariff.checkBound α ≤ C) (hC₄ : Tariff.price ξ ξ ≤ C^2)
    (hC₅ : α⁻¹ ≤ C) (hh : 0 < C₀) (hC₆ : C₀^2 ≤ C)
    (hC₇ : 4*Roving.cost (Fin 7) d (Tariff.price ξ ξ) ≤ C)
    (hR₁ : R₁ ≤ R₂) (hκ : 0 < R) (hκ' : R ≤ 1) (hR' : 14*R ≤ R₁)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (ha : 0 < a) (hsmall : (4*d*Tariff.price ξ ξ+1)*C₀*(3*ε) ≤ a)
    (hB : 1 ≤ B₀) (hΛ : B₀ ≤ Λ)
    (hcut : Cutback.price C (1+C) Conduit.frameBudget R₁ R₂ Λ B₀ ≤ a)
    (hβ : 0 < β) (hm : 0 < m) (hm' : m ≤ ε) (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (hβ₀ : 0 < β₀) (hR : Beacon.fee (Fin 7) d * (R*Λ) + 1/β₀^2 ≤ ε^2)
    (hB₂ : 0 ≤ B) (hsm : 4*(m+β^2*m+b^2*(2*(12*B))) ≤ ε^2)
    (hb : 0 < b) (hfit : Willow.Fit D d ξ c ε a)
    (hn : 1 ≤ n) (hn' : 150000 ≤ n*ξ) (hB' : B = Reed.price (32*n))
    (hR₂ : R₂ = 100*(32*n)*K)
    (hc₁ : 0 < t) (hc₂ : 10^65*t ≤ a)
    (hM : 1 ≤ M) (hM' : C₀ ≤ t*M^3)
    (hK : 8 ≤ K) (hK' : C₀ ≤ t*√(K/8)) (hu : C₀^2 ≤ t^2*B₀)
    (hF : 3 ≤ F) (hF' : 2*C₀^2 ≤ F^2) (hμ : 0 < μ)
    (hμ' : 4*10^165*Dew.factor (Fin 7) d b B (2/m)*F*μ ≤ a)
    (hμ₁ : 6 ≤ μ*√K) (hμ₂ : 3*√(√α) ≤ μ) (hμ₃ : √K*√α ≤ μ)
    (hf₁ : Mirror.fee (Fin 7) d*(96*(8*R₂)*√α*4000000)/m ≤ ε^2/2)
    (hf₂ : 4000000^3/β^2 ≤ ε^2/2) :
    ∀ᶠ z : ℝ in atTop, ∀ x, Zone x z → ∀ᶠ L : ℕ in atTop,
      ∀ [NeZero L] {N : ℕ} {ψ : Wave (Site L)}, State .hard N ψ →
      (1-ε)*x^4*volume L ≤ N → (N:ℝ) ≤ (1+ε)*x^4*volume L →
      kinetic ψ ≤ C₀^2*(x^10/z^2)*volume L →
      D*(x^10/z^2)*volume L ≤ Truncated.band (γ^2) ψ := by
  have hr₂ : 0 < R₂ := by linarith only [hκ,hR',hR₁]
  have hα₁ : α ≤ 1 := by linarith only [hα']
  have hsl := Beacon.slack_pos (Fin 7) hd hm
  obtain ⟨δ,ρ₀,τ₀,htune⟩ := Tariff.tune hα (zero_lt_one.trans_le hB) hξ
  obtain ⟨H,⟨⟨hH₃,hcap⟩,hrate⟩,hH,hcost⟩ := (((eventually_ge_atTop (3:ℝ)).and
    (Shoal.uniform hh hsl) |>.and (LakeTip.uniform hh hc₁ hM hM' hK hK' hB hu)).and
    (Beacon.start_small C₀ β₀ hm)).exists
  obtain ⟨δ₁,⟨⟨⟨hδ,hδ'⟩,hcap'⟩,hrate'⟩,hreg⟩ :=
    ((((Harbor.positive.and (Harbor.below (by norm_num : (0:ℝ)<1/128))).and
      hcap).and hrate).and (Shoal.region_choice hM hH₃ hK)).exists
  obtain ⟨η,hη,hfar⟩ := Willow.band Escort.seven hα hα₁ hc hd hd' hC hC₁ hC₂ hC₃ hC₄
    hC₅ hh hC₆ hC₇ hR₁ hκ (by linarith only [hκ,hR']) hξ hξ' hγ hγ' ha hsmall hB hΛ
    hcut htune hβ hm hm' hε (by linarith only [hε']) hβ₀ hR hB₂ hsm hH hcost
    (by positivity : 0 ≤ R₂/R) hb hfit
  filter_upwards [hfar,hcap',hrate',hreg,
    Brook.range (C:=C₀) hK hF hμ hμ₁ hμ₂ hμ₃ hδ,
    Inlet.radii (K:=K) hH hκ hB hΛ htune.2.1 hγ hα,
    Inlet.arc hδ (by linarith only [hδ']) hα hα' hr₂ hξ hη,
    Beacon.far_small (R₂/R) C hm] with z hz hcap₀ hrate₀ hreg₀ hnear hrad harc hp x p
  obtain ⟨hw,hg,hnB,hvi,hus,hτ⟩ := hrad x p
  obtain ⟨hre,hrξ,hx,n₀,hn₀,θ,hθ,hθ',hθ₀,hθ₁,hθ₂,hgrid⟩ := harc x p
  obtain ⟨hs,hsv,hsR,hrg,hvr,hrρ,hext⟩ := Inlet.basic p hκ hκ' hK hR' hR₂ hn
  obtain ⟨ht,htw,hwB,hBu,huv,hui⟩ := Inlet.chain p hα hα₁ hB hΛ hus hs hsv hvi
  have hδθ : angular δ₁ x z ≤ θ := by linarith only [hθ,Crest.width_pos p hδ]
  have hθM : θ ≤ angular M x z := by
    rw [angular]
    linarith only [hθ₀,mul_le_mul_of_nonneg_right hM (mul_pos p.pos p.zpos).le]
  have hθs := hθ₀.trans hx
  have hrθ := hre.trans hδθ
  have hwu := hwB.trans hBu
  have htu := htw.trans hwu
  have hwp := p.width_pos
  have h₀ := hs.trans_le hsv
  filter_upwards [Inlet.mesh p hH hF hη htune.1 hκ] with L hmsh L₀ N ψ hψ hn₁ hn₂ hk
  obtain ⟨hL,hS,hLw,hρw,hτL,hFL,hsL,hwL⟩ := hmsh
  have hv := volume_pos L
  have hN : (N:ℝ) ≤ 2*x^4*volume L :=
    hn₂.trans (by gcongr;linarith only [hε'])
  have hN' : x^4*volume L/2 ≤ N := by
    linarith only [hn₁,mul_le_mul_of_nonneg_right hε' (show 0 ≤ x^4*volume L by positivity)]
  have hlow : Low ψ N C₀ x z := ⟨p,hψ,hN,hh,hk⟩
  obtain ⟨he,hsf,hW,hrf,hls,hlr⟩ := Inlet.windows hs (hsv.trans hvr) (hrθ.trans hθs) hsL
  obtain ⟨R₀,hwindow,hmin,hmax,hcard⟩ := Inlet.crossing hn hn' hξ hξ' h₀
    (hls.trans (mul_le_mul_of_nonneg_right hsv (Nat.cast_nonneg L))) hrg (hrθ.trans hθs)
  rw [←hB'] at hcard
  have hclose : R₀+16*(K*x^2*z^2) ≤ θ := by linarith only [hmax,hrθ,hmin,h₀]
  obtain ⟨j,hj,hregion⟩ := hreg₀ x p L hτL N hN' hN θ hθ hθ' _ hmin hclose
  obtain ⟨harea,hocc⟩ := hcap₀ x p L hτL θ hθ hθ' hθs
  have hrate₁ := hrate₀ x p L hτL N ψ hlow θ hδθ hθM (by linarith only [hθs]) j hj
  have hdew := hnear x p L hFL N ψ hlow θ hδθ hθ₀
  have hts := htu.trans huv
  have hsr := hsv.trans hvr
  have htr := hts.trans hvr
  have hrs := hrθ.trans hθs
  have hmid : 2*(R₀+16*(K*x^2*z^2)) ≤ R₂*x^2*z^2 := by
    linarith only [hmin,h₀,hmax]
  exact hz x p L hL hS hw hLw hρw (hBu.trans_lt hui) hg hus hψ hn₁ hn₂ hk he hsf hwindow
    (by linarith only [hmin,h₀,hmax,hsv]) (hmid.trans hrξ) le_rfl hsR hmid
    (hsr.trans hrθ) hsv (by linarith only [hsr,hrθ,hθ₁,hα]) hθ₁ hθ₂ hW hrf
    ht (by linarith only [ht,htr]) (by linarith only [htr,hrs])
    (hτL.trans (mul_le_mul_of_nonneg_right hτ (Nat.cast_nonneg L))) (htu.trans_lt hui)
    (Inlet.fee p hf₁ hf₂) (by unfold extent;linarith only [hrs]) hlr hτ
    (hτ.trans htu) hui rfl (hwp.trans_le hwu)
    (by linarith only [huv,hvr,hrs]) (by linarith only [hs,hus])
    (hwL.trans (mul_le_mul_of_nonneg_right hwu (Nat.cast_nonneg L)))
    (hp x p) (by linarith only [hext,hsr,hrs]) (by linarith only [hsr,hrs])
    hls (hmid.trans_eq hrρ) harea (hocc N ψ hlow) hgrid hn₀ hregion hdew
    (Brook.energy hlow hN' hF') hcard hvi (by linarith only [hmax,hrθ,h₀,hvr])
    (hwL.trans (mul_le_mul_of_nonneg_right hwB (Nat.cast_nonneg L)))
    (hN.trans (mul_le_mul_of_nonneg_right hnB hv.le)) (hBu.trans huv)
    (hrate₁.trans (by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc₂ (by positivity)) hv.le))
    (Brook.bill p hμ')

end Landing
end Moat
