module

public import Moat.BeaconJoint

/-! # Joint bounds for the first record in a finite box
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
def slack (I : Type) [Fintype I] (d m : ℝ) := min m (m/Mirror.fee I d)

theorem slack_pos (I : Type) [Fintype I] [Nonempty I] (hd : 1 < d) (hm : 0 < m) :
    0 < slack I d m :=
  lt_min hm (div_pos hm (fee_pos I hd))

theorem small_area (hd : 1 < d) {f : Site L → ℝ}
    (ha : area f ≤ slack I d m*x^4*𝑉) :
    Mirror.fee I d * (area f/𝑉) ≤ m*x^4 := by
  have hv := volume_pos L
  have hf := fee_pos I hd
  rw [←mul_div_assoc,div_le_iff₀ hv]
  refine (mul_le_mul_of_nonneg_left ha hf.le).trans ?_
  rw [←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((le_div_iff₀' hf).mp (min_le_right ..)) (by positivity)) hv.le

theorem build (p : Zone x z) (hψ : State .hard N ψ) (hn : (N:ℝ) ≤ 2*x^4*𝑉)
    (hk : kinetic ψ ≤ C^2*(x^10/z^2)*𝑉) (hd : 1 < d) (hp : Palette i₀ i₁ i₂ i₃)
    (hm : 0 < m) (hm' : m ≤ 1)
    (hH : 1 ≤ H) (hs : startCost*(2*β^2)*(C^2/H^2) ≤ m)
    (ha : 0 ≤ A) (hf : farCost b*(x*z)^2*(2*A) ≤ m)
    (hb : 0 ≤ b) (hu : extent b*r ≤ 1/2) (hr : 0 < r) (hr' : 28*r ≤ 1/4)
    (hl : 1 ≤ r*L) (hq : Narrow (b*r) 𝒬) (hQ : ∀ o k, ∑ j, (Q o j k)^2 ≤ A/2)
    (hθ : 0 < θ) (hθ' : 2*θ ≤ 1/4) (ht : t ≤ 1/4)
    (ht' : t = Crest.depth H x z) (hu' : t ≤ u)
    (harea : area 𝒇 ≤ slack I d m*x^4*𝑉)
    (hg : (N:ℝ) ≤ Spectral.mass ψ 𝒇 + slack I d m*x^4*𝑉) :
    let E := parts 𝒵 (scarf θ t u β)
    let T := prime d x z i₀ i₁ i₂ i₃ 𝒯 E Q 𝒇 (pow_pos p.pos 4) (mul_pos hm (pow_pos p.pos 4))
    Mirror.fee I d * (area 𝒇/𝑉) ≤ m*x^4 ∧
    4*x^4 * outlay x z 𝒯 E Q ψ ≤ (1+2*m)*x^4*𝑉 + N ∧
    3*N ≤ 4*readout d T 𝒇 𝒇 ψ + (1+23*m)*x^4*𝑉 := by
  subst t
  have hx := pow_pos p.pos 4
  have h := Pane.frame hr (by linarith) hl
  have h₁ := leakage p hH hs hu' hk θ
  have h₂ := remote hψ ha hn hQ hf
  have h₃ := small_area hd harea
  have h₄ := hg.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (min_le_left m (m/Mirror.fee I d)) hx.le) (volume_pos L).le))
  exact ⟨h₃,price hψ hx h hθ hθ' ht h₁ h₂,signal hψ h hr' hb hu hl hq hθ hθ' ht hd hp
    h₃ (mul_pos hm hx) hx hm' h₄ h₁ h₂⟩

end Beacon
end Moat
