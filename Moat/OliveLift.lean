module

public import Moat.OliveScreen
public import Moat.OliveFund

/-! # Low-frequency replacement of the rear test with an explicit squared error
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

open Moat.Sieve
variable {σ : Site L → ℝ}
local notation "𝑨" => filterTest σ 𝑺
local notation "𝑿" => (fun y v => ∑ k, ‖lower (𝑭 y k) (𝑺 y v) - ((2*a₀:ℝ):ℂ) • 𝕮 y k v‖^2)
local notation "𝒜" => (fun y v => ∑ k, ‖lower (𝑭 y k) (𝑨 y v) - ((2*a₀:ℝ):ℂ) • 𝕮 y k v‖^2)

local notation "𝒟" => (a₀*volume L + (∑ k, Spectral.mass ψ (P k)) -
    4*a₀*(Ray.quota d 𝕭 ψ+a₀*Relay.energy d 𝕮 ψ))
local notation "𝑳" => tail σ (fun y => 𝑷 y 𝒘)

theorem screened (hd : 1 < d) (ht : Mirror.fee I d * (area f₀/volume L) ≤ c₀)
    (hi : i ≠ j) (hl : i ≠ l) (hn : Clear i₀ i j l) (hs : i₀ ≠ i₃)
    (hσ : Sieve.Bounded σ) (y : Site L) (v : Wave (Space I (Site L))) :
    𝒜 y v ≤ 6*a₀*‖𝑨 y v - 𝑺 y v‖^2 + 2*10^14*slack (𝑭 y) h₀ v + 2*𝑿 y v := by
  have he : 𝒜 y v ≤ 2*localMass (𝑭 y) (𝑨 y v - 𝑺 y v) + 2*𝑿 y v := by
    rw [localMass,mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    have hh := Escort.young zero_lt_one (lower (𝑭 y k) (𝑨 y v - 𝑺 y v))
      (lower (𝑭 y k) (𝑺 y v) - ((2*a₀:ℝ):ℂ) • 𝕮 y k v)
    rw [map_sub,sub_add_sub_cancel] at hh
    rw [div_one,one_add_one_eq_two] at hh
    rw [map_sub]
    exact hh
  have hh := Olive.screen (f:=f) (g:=g) (U:=U) (W:=W) (ha:=ha) (b:=b)
    (hc:=hc) (h₀:=h₀) (P:=P) (β:=β) hd ht hi hl hn hs hσ y v
  linarith only [he,hh]

set_option maxHeartbeats 1200000 in
theorem lift (hd : 1 < d) (h : Colors i₀ i₁ i₂ i₃ i₄ i₅)
    (ht : Mirror.fee I d * (area f₀/volume L) ≤ c₀)
    (hi : i ≠ j) (hl : i ≠ l) (hn : Clear i₀ i j l) (hu : ‖ψ‖ = 1)
    (hσ : Sieve.Bounded σ) :
    (∑ y, 𝒜 y 𝒘) ≤ 10^15*𝒟 + 48*a₀*𝑳 := by
  have he := sum_le_sum (s:=univ) fun y _ =>
    screened (i₁:=i₁) (i₂:=i₂) (i₄:=i₄) (i₅:=i₅) (f:=f) (g:=g) (U:=U) (W:=W) (ha:=ha) (b:=b) (β:=β)
      (S:=S) (δ:=δ) (s:=s) (e:=e) (Q:=Q) (hc:=hc) (h₀:=h₀) (P:=P)
      hd ht hi hl hn h.seed.symm hσ y 𝒘
  simp only [sum_add_distrib,←mul_sum,filter_apply] at he
  rw [tail_eq] at he
  have hm := mul_le_mul_of_nonneg_left
    (compare_tail hσ (fun y => 𝑺 y 𝒘) (fun y => 𝑷 y 𝒘)) h₀.le
  have hx : (∑ y, slack (𝑭 y) h₀ 𝒘) ≤ 𝒟 := slacks hd h ht hi hl hn hu
  have hy : a₀*(∑ y, ‖𝑺 y 𝒘 - (2:ℂ) • 𝑷 y 𝒘‖^2) + (∑ y, 𝑿 y 𝒘) ≤ 𝒟 :=
    Olive.trace hd h ht hi hl hn hu
  have hz : 0 ≤ 𝒟 := (sum_nonneg fun _ _ => positive ..).trans hx
  have hw : 0 ≤ ∑ y, 𝑿 y 𝒘 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  simp only [filter_apply] at ⊢
  refine he.trans ?_
  linarith only [hm,hx,hy,hz,hw]

end Olive
end Moat
