module

public import Moat.TwinBudget

/-! # Two concrete carrier tests with no operator hypotheses
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Twin
open Moat.Chords Moat.Shear Moat.Spectral Moat.Ascent Moat.Pane
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}

open Moat.Escort Moat.Axial Moat.Mirror Moat.Receiver Moat.Cloud Moat.Aperture
variable {x z H δ w m β u c b θ a s τ ε D R β₀ Λ ρ : ℝ}
    {N : ℕ} {ψ : Wave (Site L)} {Z W Y Z₀ : Finset (Site L)}
    {I : Type} [Fintype I] [Nonempty I] {i₀ i₁ i₂ i₃ i j l : I}
    {J₀ : Type} [Fintype J₀] {U : J → Site L → ℝ} {Q₀ : Bool → J₀ → Site L → ℝ}
    {f g : Site L → ℝ}
local notation "𝒵" => pieces L r
local notation "𝑌" => pieces L s
local notation "𝑉" => volume L
local notation "𝒇" => Axial.core (L:=L) θ τ
local notation "𝒈" => outer (L:=L) θ τ t
local notation "𝑭" => clip 𝑌 θ τ
local notation "𝑬" => parts 𝑌 (scarf θ τ u β₀)
local notation "𝑸" => Roving.grid 𝒵 Q₀

set_option maxHeartbeats 800000 in
theorem ready (p : Zone x z) (hψ : State .hard N ψ) (hn : (N:ℝ) ≤ 2*x^4*𝑉)
    (hd : 1 < d) (hd' : d ≤ 2) (hp : Scheme i₀ i₁ i₂ i₃ i j l)
    (hw : Admissible (8*r) W) (hz : Frame r 𝒵)
    (ht : 0 < t) (htr : t ≤ 8*r) (ht' : t ≤ 1/100) (hL : 1 ≤ t*L)
    (hβ : 0 < β) (hm : 0 < m) (hm' : m ≤ ε) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hcost : Escort.price I d r t (m*x^4) β ≤ ε^2)
    (hr : extent 1*r ≤ 1/2) (hl : 1 ≤ r*L) (hN : Narrow r (bothAxes Q₀))
    (hB : 0 ≤ B) (hq : ∀ o, ∑ k, area (Q₀ o k) ≤ B*Ascent.width x z*𝑉)
    (hQ : ∀ o, Receiver.inside δ (Q₀ o)) (hU : Receiver.inside δ U)
    (ht₀ : t < δ) (hθ : 0 < θ) (hθ' : 2*θ ≤ 1/4) (hτ : τ ≤ t)
    (hτ' : τ ≤ u) (hu : u < δ) (hβ₀ : 0 < β₀)
    (hY : Frame s 𝑌) (hs : s = R*x^2*z^2) (hu' : u = Λ*Ascent.width x z)
    (hu₀ : 0 < u) (hu₁ : u ≤ 1/100) (hus : u ≤ 14*s) (hl₀ : 1 ≤ u*L)
    (hR : Beacon.fee I d * (R*Λ) + 1/β₀^2 ≤ ε^2)
    (hD : 0 ≤ D) (hsm : 4*(m+β^2*m+b^2*(2*D)) ≤ ε^2)
    (hM : ∑ k, Spectral.mass ψ (U k) ≤ D*N)
    (harea : area 𝒇 ≤ Beacon.slack I d m*x^4*𝑉)
    (hg : (N:ℝ) ≤ Spectral.mass ψ 𝒇 + Beacon.slack I d m*x^4*𝑉)
    (hb : 4*x^4 * outlay x z 𝑭 𝑬 𝑸 ψ ≤ (1+2*m)*x^4*𝑉 + N)
    (hT₀ : let T := prime d x z i₀ i₁ i₂ i₃ 𝑭 𝑬 𝑸 𝒇 (pow_pos p.pos 4) (mul_pos hm (pow_pos p.pos 4))
      3*N ≤ 4*readout d T 𝒇 𝒇 ψ + (1+23*m)*x^4*𝑉) :
    let V := bank d x z i₀ i₁ i₂ i₃ 𝑭 𝑬 𝑸 𝒇 (pow_pos p.pos 4) (mul_pos hm (pow_pos p.pos 4))
    let A₁ := send d β b i j l W 𝒇 𝒈 U (mul_pos hm (pow_pos p.pos 4)) i 𝒇
    let A₂ := send d β b i j l W 𝒇 𝒈 U (mul_pos hm (pow_pos p.pos 4)) j 𝒈
    let χ := Roving.pad 𝒵 W r
    let V₀ := Escort.combine A₁ A₂ χ Conduit.center V
    let T₀ := Beacon.whole d i₀ i₁ 𝑌 θ τ u V
    let T := Beacon.mainTest d i₀ 𝑌 θ τ (carry A₁ V)
    let S := Conduit.errorTest d i₀ i₁ 𝑌 θ τ u χ (carry A₁ V) (carry A₂ V)
    (∀ o y, idle d (T₀ o y)) ∧ (∀ o y v, ‖T₀ o y v‖ ≤ 2*‖v‖) ∧
    (∀ o y, idle d (T o y)) ∧ (∀ o y v, ‖T o y v‖ ≤ 1*‖v‖) ∧
    (∀ y, Ray.aligned (fun o => T o y (record I d ψ))) ∧
    (∀ o y, idle d (S o y)) ∧ (∀ o y v, ‖S o y v‖ ≤ 3*ε*‖v‖) ∧
    (∀ y k, idle d (V₀ y k)) ∧ (∀ y k, Relay.restricted δ d (V₀ y k)) ∧
    (∀ y v, ∑ k, ‖V₀ y k v‖^2 ≤ 4/x^4*‖v‖^2) ∧
    (∀ y v, ∑ k, ‖Relay.privateList d i₂ (byAxis (Label L) Q₀) V₀ y k v‖^2 ≤
      (4*Roving.cost I d B)/(x^2*z^2)*‖v‖^2) ∧
    4*x^4*(Ray.quota d T ψ+x^4*Relay.energy d V₀ ψ) ≤ (1+15*ε)*x^4*𝑉+N ∧
    3*N ≤ 4*readout d T 𝒇 𝒇 ψ + (1+27*ε)*x^4*𝑉 := by
  intro V A₁ A₂ χ V₀ T₀ T S
  have hx := pow_pos p.pos 4
  have hv := volume_pos L
  have hm₀ := mul_pos hm hx
  have hf := Beacon.small_area hd harea
  have ht₁ : t ≤ 1/4 := by linarith only [ht']
  have he (k : Site L) := outer_live (k:=k) (θ:=θ) hτ
  have hF := clip_apart hθ hθ' (hτ.trans ht₁) 𝑌
  have hP := hτ.trans_lt ht₀
  have h₀ := outer_unit (L:=L) hθ hθ' hτ ht₁
  obtain ⟨hi,hb₀,ha,hV,hV',h₁,h₂,h₃,h₄⟩ := Escort.assembly p hd hp hw hz ht htr ht' hL
    h₀ he hβ hm₀ hε hε' hcost hr hl hN hB hq hm₀ hf b U 𝑭 𝑬 Conduit.center hF
    (clip_inside hP _ _) (scarf_low hτ' hu _ _ _) hQ hU (core_low hP _) ht₀ hψ.unit hf
  obtain ⟨hT,hT',hS,hS'⟩ := Escort.extra_test p hd hp hw hz ht htr ht' hL h₀
    he hβ hm₀ hε hε' hcost hm₀ hf hβ₀ hY hs hu' hu₀ hu₁ hus hτ' hl₀ hR hF b U 𝑸
  refine ⟨hT,hT',hi,hb₀,ha,hS,hS',hV,hV',h₁,h₂,budget hx hv hn hε hε' hm' h₃ hb,?_⟩
  have hout := outer_mass hψ hθ hθ' hτ ht₁
  have hmain := (le_add_of_nonneg_left (Spectral.mass_nonneg ..)).trans hout
  have hpay := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (min_le_left m (m/Mirror.fee I d)) hx.le) hv.le
  exact retain hx hv hd hd' hn hε hε' hm hm' hD hsm (Spectral.mass_nonneg ..) hmain
    (area_nonneg _) (harea.trans hpay) hout (hg.trans (add_le_add le_rfl hpay)) hM hT₀ h₄

end Twin
end Moat
