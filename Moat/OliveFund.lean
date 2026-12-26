module

public import Moat.OlivePoint

/-! # Summing the local occupation deficits on the recorded wave
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Olive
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

open Moat.Sorrel
local notation "𝑺" => (fun y => 𝔸 y ∘ₗ 𝒖 y)
local notation "𝑷" => (fun y v => ∑ o, 𝕭 o y v)
local notation "𝑸" => (fun y v => ‖𝑷 y v‖^2 + a₀*∑ k, ‖𝕮 y k v‖^2)
local notation "𝒎" => (fun y v => a₀*‖v‖^2 + localMass (𝑭 y) v)
local notation "𝑬" => (fun y v => 𝒎 y v - 4*a₀*𝑸 y v)


local notation "𝒟" => (a₀*volume L + (∑ k, Spectral.mass ψ (P k)) -
    4*a₀*(Ray.quota d 𝕭 ψ+a₀*Relay.energy d 𝕮 ψ))

theorem account (hd : 1 < d) (hu : ‖ψ‖ = 1) :
    (∑ y, 𝑬 y 𝒘) = 𝒟 := by
  simp only [sum_sub_distrib,sum_add_distrib,←mul_sum]
  rw [mass_pull hd,preserve I hd,hu,one_pow,sum_const,card_univ,card_site,
    nsmul_eq_mul,Nat.cast_pow,mul_one]
  rfl

theorem slacks (hd : 1 < d) (h : Colors i₀ i₁ i₂ i₃ i₄ i₅)
    (ht : Mirror.fee I d * (area f₀/volume L) ≤ c₀)
    (hi : i ≠ j) (hl : i ≠ l) (hn : Clear i₀ i j l) (hu : ‖ψ‖ = 1) :
    (∑ y, slack (𝑭 y) h₀ 𝒘) ≤ 𝒟 := by
  rw [←account hd hu]
  exact sum_le_sum fun y _ => unweighted hd h ht hi hl hn y 𝒘

theorem trace (hd : 1 < d) (h : Colors i₀ i₁ i₂ i₃ i₄ i₅)
    (ht : Mirror.fee I d * (area f₀/volume L) ≤ c₀)
    (hi : i ≠ j) (hl : i ≠ l) (hn : Clear i₀ i j l) (hu : ‖ψ‖ = 1) :
    a₀*(∑ y, ‖𝑺 y 𝒘 - (2:ℂ) • 𝑷 y 𝒘‖^2) +
      (∑ y, ∑ k, ‖lower (𝑭 y k) (𝑺 y 𝒘) - ((2*a₀:ℝ):ℂ) • 𝕮 y k 𝒘‖^2) ≤ 𝒟 := by
  rw [mul_sum,←sum_add_distrib,←account hd hu]
  exact sum_le_sum fun y _ => point hd h ht hi hl hn y 𝒘

end Olive
end Moat
