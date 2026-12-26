module

public import Moat.JadeSettled

/-! # Low-frequency saturation in the canonical thermodynamic limit
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Jade
open Moat.Ruler Moat.Chords Moat.Cloud Moat.Aperture Moat.Laurel Moat.Spectral
variable {L N : ℕ} [NeZero L] {x y θ p τ δ η a D : ℝ}
    {n : ℕ} {ψ : Wave (Site L)} {s : Base L x y}
local notation "𝒔" => (x^800*y^(1000000000:ℤ))
local notation "𝒗" => (p+16*𝒔)
local notation "𝑽" => volume L
local notation "𝒁" => pieces L 𝒔
local notation "𝒆" => (y^(-8:ℤ))
local notation "𝒘" => (x^800/y)
local notation "𝛂" => (y^(-100000:ℤ))
local notation "𝒖" => (x^800*y^(-2500000000:ℤ))
local notation "𝒃" => (y^(10000000:ℤ))
local notation "𝒕" => (x^1200*y^(400:ℤ))
local notation "𝒏" => x^1600
local notation "𝑱" => ⌈y^4⌉₊
local notation "𝒓" => (1+𝒆)
local notation "𝑰₁" => Contour.phaseI
local notation "𝑪" => Truncated.cost a ψ
local notation "𝔘" => primary s θ p n
local notation "𝔙" => rear s θ p n
local notation "𝑼" => Stem.input 𝒓 𝔘 ψ
local notation "𝔓" => (profile L x y)
local notation "𝖊" => Laurel.error a D y
local notation "𝜇" => Tray.distribution (Cloud.part L 𝒖) 8
set_option exponentiation.threshold 6000
set_option maxHeartbeats 800000

local notation "𝛘" => (mask L 𝒘 τ)
local notation "𝔗" => Olive.tail 𝛘 (lead s θ p n ψ)

open Moat.Dilute Moat.Truncated
variable {ρ K : ℝ} {u : Repulsion}
local notation "𝓵" => 𝓝[>] (0:ℝ)
local notation "𝑷" => parameter u
local notation "𝝁" => lossPrice u
local notation "𝒶" => comparison u

theorem data (u : Repulsion) (K : ℝ) (ht : 0 < τ) :
    ∀ᶠ y : ℝ in atTop, 10^200 ≤ y ∧ ample (comparison u) y ∧
      𝑰₁/2 ≤ ceiling K y ∧ 1/y ≤ lossPrice u ∧ 1+9*parameter u ≤ 𝑰₁/2*y ∧
      y^(-8:ℤ) ≤ τ^2 ∧ Laurel.error (comparison u) (ceiling K y) y ≤ τ^6 := by
  have hm := (tend K).eventually_const_lt (half_lt_self Contour.phaseI_pos)
  have hv : Tendsto (fun y : ℝ => y^(-8:ℤ)) atTop (𝓝 0) := by
    simpa only [id_eq,zpow_neg,zpow_ofNat,Pi.inv_apply,inv_pow,zero_pow (by decide : 8 ≠ 0)] using
      (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).inv_tendsto_atTop.pow 8
  have hh := Laurel.limit tendsto_id (tend K) (comparison u)
  filter_upwards [eventual_data u,hm,Ascent.eventually_price (a:=1+9*parameter u)
    (half_pos Contour.phaseI_pos),hv.eventually (ge_mem_nhds (pow_pos ht 2)),
    hh.eventually (ge_mem_nhds (pow_pos ht 6))] with y hy hd hu ht₀ he
  exact ⟨hy.1,hy.2.1,hd.le,hy.2.2.1,hu,ht₀,he⟩

theorem boxes (hx : 0 < x) (hs : x*y^depth ≤ 1)
    (hn : 0 < 𝒏) (hn' : 𝒏 < 1)
    (hlarge : 10^200 ≤ y) (hy : ample 𝒶 y)
    (hd : 𝑰₁/2 ≤ ceiling K y) (hμ : 1/y ≤ 𝝁) (hu : 1+9*𝑷 ≤ 𝑰₁/2*y)
    (hl : -log x ≤ y^2) (ho : log (1/𝒘) ≤ y^2/2+1)
    (ht : 0 < τ) (ht' : τ ≤ 1/10) (ht₀ : 𝒆 ≤ τ^2)
    (hdef : Laurel.error 𝒶 (ceiling K y) y ≤ τ^6)
    (hb : reduced u 𝒏 < bound K x y)
    (R M : ℕ → ℕ) (hR : Tendsto R atTop atTop)
    (hM : Tendsto (fun j => density (R j) (M j)) atTop (𝓝 𝒏)) :
    ∀ᶠ j in atTop, 0 < R j ∧ M j ≤ (R j)^2 ∧ box u (R j) (M j) < bound K x y ∧
      ∀ [NeZero (R j)], ∃ s : Base (R j) x y, settled u (M j) K τ s := by
  have hp : 0 < y := lt_of_lt_of_le (by norm_num) hlarge
  have he : 0 < 𝒆 := by positivity
  have h₁ : (1-𝒆/2)*𝒏 < 𝒏 := by nlinarith only [mul_pos he hn]
  have h₂ : 𝒏 < (1+𝒆)*𝒏 := by nlinarith only [mul_pos he hn]
  filter_upwards [eventual_small hn' hR hM,
    (reduced_bulk u hn hn' R M hR hM).eventually_lt_const hb,
    hR.eventually (base_eventually hx hlarge hs),hM.eventually_const_lt h₁,
    hM.eventually_lt_const h₂] with j hj hc s hl₁ hl₂
  refine ⟨hj.1,hj.2,hc,?_⟩
  intro hL
  exact ⟨s,settle s hy hd hμ hu hl ho ht ht' ht₀ hdef hl₁.le hl₂.le⟩

theorem canonical (u : Repulsion) (hk : constantTerm u < K)
    (ht : 0 < τ) (ht' : τ ≤ 1/10) :
    ∀ᶠ ρ in 𝓵, ∀ R M : ℕ → ℕ, Tendsto R atTop atTop →
    Tendsto (fun j => density (R j) (M j)) atTop (𝓝 ρ) →
    ∀ᶠ j in atTop, 0 < R j ∧ M j ≤ (R j)^2 ∧
      box u (R j) (M j) < bound K (Canopy.X ρ) (Canopy.Y ρ) ∧
      ∀ [NeZero (R j)], ∃ s : Base (R j) (Canopy.X ρ) (Canopy.Y ρ),
        settled u (M j) K τ s := by
  filter_upwards [Dilute.small,above u hk,Canopy.infinity.eventually (data u K ht)]
    with ρ hρ hb h
  obtain ⟨hlarge,hy,hd,hμ,hu,ht₀,hdef⟩ := h
  have hx := Canopy.positive ρ
  have hh := Canopy.root hρ.1
  have hy₀ : 0 < Canopy.Y ρ := sqrt_pos.mpr (twice_pos hρ.2.2)
  have he : (Canopy.Y ρ)^2 = twiceLog ((Canopy.X ρ)^1600) := by
    rw [hh];exact sq_sqrt (twice_pos hρ.2.2).le
  have hl : 1 < ell ((Canopy.X ρ)^1600) := by rw [hh];exact hρ.2.2
  obtain ⟨hs,hx'⟩ := separated hx hlarge hl he
  intro R M hr hm
  exact boxes hx hs (pow_pos hx _) (by rw [hh];exact hρ.2.1) hlarge hy hd hμ hu hx'
    (close_log hx hy₀ hl he) ht ht' ht₀ hdef (by rw [hh];exact hb)
    R M hr (by rw [hh];exact hm)

end Jade
end Moat
