module

public import Moat.Beacon

/-! # Paying for the same lists in the signal and in the kinetic estimate
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Beacon
open Moat.Chords Moat.Shear Moat.Spectral Moat.Ascent Moat.Pane
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}

open Moat.Cloud Moat.Axial Moat.Receiver Moat.Mirror
variable {x z H δ w m β u c b : ℝ} {N : ℕ} {ψ : Wave (Site L)} {Z : Finset (Site L)}
    {Q : Bool → J → Site L → ℝ} {e : Bool → Site L → ℝ}
    {θ : ℝ} {I : Type} [Fintype I] [Nonempty I] {i₀ i₁ i₂ i₃ : I}
local notation "𝒵" => pieces L r
local notation "𝒯" => clip (pieces L r) θ t
local notation "𝒬" => bothAxes Q
local notation "𝒇" => Axial.core (L:=L) θ t
local notation "𝑉" => volume L
local notation "𝑇" => m*x^4*volume L
theorem combined
    (hs : startCost * ∑ o, Spectral.mass ψ (e o) ≤ 𝑇)
    (hf : farCost b*(x*z)^2*(∑ j, Spectral.mass ψ (𝒬 j)) ≤ 𝑇) :
    Axial.penalty b (x*z) e 𝒬 ψ ≤ 2*𝑇 ∧
      (∑ o, Spectral.mass ψ (e o)) + (x*z)^2*(∑ j, Spectral.mass ψ (𝒬 j)) ≤ 2*𝑇 := by
  have hu := sum_nonneg (s:=univ) fun j _ => Spectral.mass_nonneg ψ (𝒬 j)
  have hv := sum_nonneg (s:=univ) fun o _ => Spectral.mass_nonneg ψ (e o)
  have he := mul_nonneg (sq_nonneg (x*z)) hu
  constructor
  · rw [penalty]
    rw [farCost] at hf
    unfold startCost at hf hs
    linarith only [hs,hf,he]
  linarith only [hs,hf,mul_le_mul_of_nonneg_right start_one hv,
    mul_le_mul_of_nonneg_right (far_one b) he]

theorem price (hψ : State .hard N ψ) (hx : 0 < x^4) (h : Frame r 𝒵)
    (hθ : 0 < θ) (hθ' : 2*θ ≤ 1/4) (ht : t ≤ 1/4)
    (hs : startCost * ∑ o, Spectral.mass ψ (e o) ≤ 𝑇)
    (hf : farCost b*(x*z)^2*(∑ j, Spectral.mass ψ (𝒬 j)) ≤ 𝑇) :
    4*x^4 * outlay x z 𝒯 (parts 𝒵 e) Q ψ ≤ (1+2*m)*x^4*𝑉 + N := by
  have he := core_unit (L:=L) hθ hθ' ht
  have hu : Spectral.mass ψ 𝒇 ≤ N := by
    rw [Spectral.mass,←mode_mass hψ]
    exact sum_le_sum fun k _ => mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀
      (he k).1 (he k).2)
  rw [outlay,mul_div_cancel₀ _ (by positivity : 4*x^4 ≠ 0),clip_mass h hθ hθ' ht,
    parts_mass h]
  linarith only [hu,(combined hs hf).2]

theorem signal (hψ : State .hard N ψ) (h : Frame r 𝒵) (hr : 28*r ≤ 1/4)
    (hb : 0 ≤ b) (hu : extent b*r ≤ 1/2) (hl : 1 ≤ r*L) (hq : Narrow (b*r) 𝒬)
    (hθ : 0 < θ) (hθ' : 2*θ ≤ 1/4) (ht : t ≤ 1/4)
    (hd : 1 < d) (hp : Palette i₀ i₁ i₂ i₃)
    (ha : Mirror.fee I d * (area 𝒇/𝑉) ≤ m*x^4)
    (hc : 0 < m*x^4) (hx : 0 < x^4) (hm : m ≤ 1)
    (hg : (N:ℝ) ≤ Spectral.mass ψ 𝒇 + 𝑇)
    (hs : startCost * ∑ o, Spectral.mass ψ (e o) ≤ 𝑇)
    (hf : farCost b*(x*z)^2*(∑ j, Spectral.mass ψ (𝒬 j)) ≤ 𝑇) :
    3*N ≤ 4*readout d (prime d x z i₀ i₁ i₂ i₃ 𝒯 (parts 𝒵 e) Q 𝒇 hx hc)
      𝒇 𝒇 ψ + (1+23*m)*x^4*𝑉 := by
  have hn := Axial.capture h hr hb hu hl hq hθ hθ' ht hd hp ha hc hx
    (mul_le_of_le_one_left hx.le hm) z e hψ.unit
  linarith only [hg,hn,(combined hs hf).1]

end Beacon
end Moat
