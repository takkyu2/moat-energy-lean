module

public import Moat.TwinRaw

/-! # The signal and the two tests from scalar cutoffs and the two input lists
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
theorem provision (p : Zone x z) (hψ : State .hard N ψ) (hn : (N:ℝ) ≤ 2*x^4*𝑉)
    (hd : 1 < d) (hd' : d ≤ 2) (hp : Scheme i₀ i₁ i₂ i₃ i j l)
    (hw : Admissible (8*r) W) (hz : Frame r 𝒵)
    (ht : 0 < t) (htr : t ≤ 8*r) (ht' : t ≤ 1/100) (hL : 1 ≤ t*L)
    (hβ : 0 < β) (hm : 0 < m) (hm' : m ≤ ε) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hcost : Escort.price I d r t (m*x^4) β ≤ ε^2)
    (hr : extent 1*r ≤ 1/2) (hl : 1 ≤ r*L) (hN : Narrow r (bothAxes Q₀))
    (hB : 0 ≤ B) (hq : ∀ o, ∑ k, area (Q₀ o k) ≤ B*Ascent.width x z*𝑉)
    (hQ : ∀ o, Receiver.inside (Ascent.inner x z) (Q₀ o)) (hU : Receiver.inside (Ascent.inner x z) U)
    (ht₀ : t < (Ascent.inner x z)) (hθ : 0 < θ) (hθ' : 2*θ ≤ 1/4) (hτ : τ ≤ t)
    (hτ' : τ ≤ u) (hu : u < (Ascent.inner x z)) (hβ₀ : 0 < β₀)
    (hY : Frame s 𝑌) (hs : s = R*x^2*z^2) (hu' : u = Λ*Ascent.width x z)
    (hu₀ : 0 < u) (hu₁ : u ≤ 1/100) (hus : u ≤ 14*s) (hl₀ : 1 ≤ u*L)
    (hR : Beacon.fee I d * (R*Λ) + 1/β₀^2 ≤ ε^2)
    (hD : 0 ≤ D) (hsm : 4*(m+β^2*m+b^2*(2*D)) ≤ ε^2)
    (hM : ∑ k, Spectral.mass ψ (U k) ≤ D*N)
    (harea : area 𝒇 ≤ Beacon.slack I d m*x^4*𝑉)
    (hg : (N:ℝ) ≤ Spectral.mass ψ 𝒇 + Beacon.slack I d m*x^4*𝑉)
    (hk : kinetic ψ ≤ C^2*(x^10/z^2)*𝑉) (hH : 1 ≤ H) (htH : τ = Crest.depth H x z)
    (h₁ : Beacon.startCost*(2*β₀^2)*(C^2/H^2) ≤ m)
    (hA : 0 ≤ A) (hf : Beacon.farCost ρ*(x*z)^2*(2*A) ≤ m) (hρ : 0 ≤ ρ)
    (hr' : extent ρ*s ≤ 1/2) (hs' : 28*s ≤ 1/4) (hls : 1 ≤ s*L)
    (hqs : Narrow (ρ*s) (bothAxes Q₀)) (hqa : ∀ o k, ∑ j, (Q₀ o j k)^2 ≤ A/2) :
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
    (∀ y k, idle d (V₀ y k)) ∧ (∀ y k, Relay.restricted (Ascent.inner x z) d (V₀ y k)) ∧
    (∀ y v, ∑ k, ‖V₀ y k v‖^2 ≤ 4/x^4*‖v‖^2) ∧
    (∀ y v, ∑ k, ‖Relay.privateList d i₂ (byAxis (Label L) Q₀) V₀ y k v‖^2 ≤
      (4*Roving.cost I d B)/(x^2*z^2)*‖v‖^2) ∧
    4*x^4*(Ray.quota d T ψ+x^4*Relay.energy d V₀ ψ) ≤ (1+15*ε)*x^4*𝑉+N ∧
    3*N ≤ 4*readout d T 𝒇 𝒇 ψ + (1+27*ε)*x^4*𝑉 := by
  have ht₁ : τ ≤ 1/4 := by linarith only [ht',hτ]
  have hqa' (o : Bool) (k : Site L) : ∑ j, (𝑸 o j k)^2 ≤ A/2 := by
    rw [Roving.square hz]
    exact hqa o k
  have hqs' := Roving.narrow hqs 𝒵
  obtain ⟨_,hb,hT₀⟩ := Beacon.build p hψ hn hk hd hp.base hm (hm'.trans hε') hH h₁ hA hf
    hρ hr' hY.1 hs' hls hqs' hqa' hθ hθ' ht₁ htH hτ' harea hg
  exact ready p hψ hn hd hd' hp hw hz ht htr ht' hL hβ hm hm' hε hε' hcost hr hl hN hB hq hQ hU
    ht₀ hθ hθ' hτ hτ' hu hβ₀ hY hs hu' hu₀ hu₁ hus hl₀ hR hD hsm hM harea hg hb hT₀

end Twin
end Moat
