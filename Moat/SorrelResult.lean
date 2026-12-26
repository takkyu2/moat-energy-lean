module

public import Moat.SorrelBudget

/-! # Quantitative transfer with the moving filter included
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Sorrel
open Moat.Chords Moat.Spectral Moat.Pane Moat.Cloud Moat.Receiver Moat.Mirror
open Moat.LocalTest Moat.Aperture Moat.Across Moat.Guard Moat.Escort
variable {L : ℕ} [NeZero L] {Z W S : Finset (Site L)}
    {I J K E H : Type} [Fintype I] [Nonempty I] [Fintype J] [Fintype K] [Fintype E] [Fintype H]
    {V : Site L → Bool × K → Op I (Site L)}
    {f g : Site L → ℝ} {U : J → Site L → ℝ} {i j l n : I}
    {a b d β t r B : ℝ} {ha : 0 < a}
local notation "𝔸" => send d β b i j l W f g U ha i f
local notation "𝔹" => send d β b i j l W f g U ha j g
local notation "𝛘" => Roving.pad Z W r
local notation "𝑮" => Escort.price I d r t a β

open Moat.Aegis
variable {δ s a₀ c₀ b₀ : ℝ} {h₀ : 0 < a₀} {hc : 0 < c₀} {ψ : Wave (Site L)}
    {i₀ i₁ i₂ i₃ i₄ i₅ : I} {P : Bool × K → Site L → ℝ} {e : E → Site L → ℝ}
    {Q : Bool → H → Site L → ℝ} {f₀ : Site L → ℝ} {q : K → Site L}
local notation "𝑯" => main I d S
local notation "𝒘" => record I d ψ
local notation "𝑅" => ((102*δ*L)^2*Spectral.occ ψ (univ \ S))
local notation "𝔘" => Aegis.front δ d s i₀ i₁ i₂ i₃ i₄ i₅ P e Q f₀ S h₀ hc
local notation "𝔙" => Aegis.rear δ d s i₀ i₁ i₂ i₃ i₄ i₅ P e Q f₀ S h₀ hc
local notation "𝑻" => combine 𝔸 𝔹 𝛘 q 𝔙
local notation "𝛬" => ((2+2*(Mirror.fee I d/2)^2)/a₀)
local notation "𝕬" => applyTo 𝔸 𝔘
local notation "𝕭" => Sill.give d i₀ (groups P) (carry 𝔸 𝔙)
local notation "𝔛" => Aegis.base δ d s i₀ i₁ i₂ i₃ i₄ i₅ P e Q f₀ S h₀ hc
variable {ε : ℝ}

open Moat.Dual
local notation "𝑭" => port d i₀ P
local notation "𝑮₀" => Aegis.reserve δ a₀ d s i₁ i₂ i₄ i₅ e Q S
local notation "𝒖" => start d i₃ f₀ hc
local notation "𝕮" => carry 𝔸 𝔙


local notation "𝔇" => Conduit.modulate 𝛘 q (carry 𝔹 𝔙)

theorem result (hd : 1 < d) (hw : Admissible (8*r) W)
    (ht : 0 < t) (htr : t ≤ 8*r) (ht' : t ≤ 1/100) (hL : 1 ≤ t*L)
    (hg : ∀ k, |g k| ≤ 1) (he : ∀ k, g k ≠ 0 → k ∈ shell L t)
    (hβ : 0 < β) (hp : 𝑮 ≤ ε^2) (hε : 0 < ε)
    (hi : i ≠ j) (hl : i ≠ l) (hz : Frame r Z) (h : Clear i₀ i j l)
    (hc₀ : Colors i₀ i₁ i₂ i₃ i₄ i₅) (hf : Mirror.fee I d*(area f₀/volume L) ≤ c₀)
    (hu : ‖ψ‖ = 1) :
    (4*a₀*Ray.quota d 𝕭 ψ + mismatch d a₀ i₀ P 𝕭 𝑻 ψ/2 ≤
      (∑ k, Spectral.mass ψ (P k))+ε^2*a₀*volume L) ∧
    (4*a₀*Relay.energy d 𝑻 ψ ≤ (1+5*ε+4*ε^2)*volume L) := by
  have hT (x : Site L) (v : Wave (Space I (Site L))) :
      ∑ k, ‖𝔇 x k v‖^2 ≤ ε^2*(1/a₀*‖v‖^2) :=
    (moving (V:=𝔙) hd hw ht htr ht' hL hg he hβ ha (by positivity : 0 ≤ 1/a₀*‖v‖^2)
      hz b i j l f U v x q (fun y => Alder.restricted hd hf y v)).trans
      (mul_le_mul_of_nonneg_right hp (by positivity))
  have hs := Alder.small hd hu h₀ hT
  unfold combine
  constructor
  · have h₁ : 4*a₀*Ray.quota d 𝕭 ψ + mismatch d a₀ i₀ P 𝕭 𝕮 ψ ≤
        ∑ k, Spectral.mass ψ (P k) := pair_budget hd hc₀ hf hi hl h
    have h₂ := mismatch_add (d:=d) (a₀:=a₀) (i₀:=i₀) (P:=P) (T:=𝕭) (V:=𝕮) (V':=𝔇) (ψ:=ψ)
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hs h₀.le]
  · have h₁ : 4*a₀*Relay.energy d 𝕮 ψ ≤ volume L := triple_budget hd hc₀ hf hi hl hu
    have h₂ := rear_add (d:=d) (V:=𝕮) (V':=𝔇) (ψ:=ψ) hε
    have h₃ := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1+1/ε)
    rw [show (1+1/ε)*(ε^2*volume L) = (ε+ε^2)*volume L by field_simp;ring] at h₃
    linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 1+ε),
      mul_le_mul_of_nonneg_left h₂ h₀.le,h₃]

end Sorrel
end Moat
