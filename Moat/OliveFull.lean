module

public import Moat.OliveLift

/-! # Replacement of the physical trimer input including the moving supplement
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
local notation "𝔇" => Conduit.modulate 𝛘 q (carry 𝔹 𝔙)
local notation "𝒞" => (a₀*volume L + (∑ k, Spectral.mass ψ (P k)) -
    4*a₀*(Ray.quota d 𝕭 ψ+a₀*Relay.energy d 𝑻 ψ))

def distance (d a₀ : ℝ) (i₀ : I) (P : Bool × K → Site L → ℝ) (T : Mirror.Test I L)
    (V : Site L → Bool × K → Op I (Site L)) (ψ : Wave (Site L)) :=
  ∑ y, ∑ k, ‖lower (port d i₀ P y k) (T y (record I d ψ)) -
      ((2*a₀:ℝ):ℂ) • V y k (record I d ψ)‖^2

variable {V' : Site L → Bool × K → Op I (Site L)} {T : Mirror.Test I L}
omit [Nonempty I] in
theorem distance_add :
    distance d a₀ i₀ P T (V+V') ψ ≤
      2*distance d a₀ i₀ P T V ψ + 8*a₀^2*Relay.energy d V' ψ := by
  rw [distance,distance,Relay.energy,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  rw [mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  simp only [Pi.add_apply,LinearMap.add_apply,smul_add,← sub_sub]
  rw [sub_eq_add_neg (_ - _)]
  have hh := Escort.young zero_lt_one
    (lower (𝑭 y k) (T y 𝒘) - ((2*a₀:ℝ):ℂ) • V y k 𝒘) (-(((2*a₀:ℝ):ℂ) • V' y k 𝒘))
  rw [norm_neg,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] at hh
  linarith only [hh]

omit [Nonempty I] in
theorem rear_le (hε : 0 < ε) (hε' : ε ≤ 1)
    (hV : 4*a₀*Relay.energy d V ψ ≤ volume L)
    (hs : a₀*Relay.energy d V' ψ ≤ ε^2*volume L) (h₀ : 0 < a₀) :
    4*a₀*Relay.energy d (V+V') ψ ≤ 4*a₀*Relay.energy d V ψ + 9*ε*volume L := by
  have h₂ := rear_add (d:=d) (V:=V) (V':=V') (ψ:=ψ) hε
  have h₃ := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1+1/ε)
  rw [show (1+1/ε)*(ε^2*volume L) = (ε+ε^2)*volume L by field_simp;ring] at h₃
  have h₄ := mul_le_mul_of_nonneg_right (show ε^2 ≤ ε by nlinarith only [hε,hε'])
    (volume_pos L).le
  linarith only [mul_le_mul_of_nonneg_left hV hε.le,mul_le_mul_of_nonneg_left h₂ h₀.le,h₃,h₄]

set_option maxHeartbeats 1400000 in
theorem full (hd : 1 < d) (hw : Admissible (8*r) W)
    (ht : 0 < t) (htr : t ≤ 8*r) (ht' : t ≤ 1/100) (hL : 1 ≤ t*L)
    (hg : ∀ k, |g k| ≤ 1) (he : ∀ k, g k ≠ 0 → k ∈ shell L t)
    (hβ : 0 < β) (hp : 𝑮 ≤ ε^2) (hε : 0 < ε)
    (hi : i ≠ j) (hl : i ≠ l) (hz : Frame r Z) (h : Clear i₀ i j l)
    (hc₀ : Colors i₀ i₁ i₂ i₃ i₄ i₅) (hf : Mirror.fee I d*(area f₀/volume L) ≤ c₀)
    (hu : ‖ψ‖ = 1) (hε' : ε ≤ 1) (hσ : Sieve.Bounded σ) :
    distance d a₀ i₀ P 𝑨 𝑻 ψ ≤ 2*10^15*(𝒞 + 10*ε*a₀*volume L) + 96*a₀*𝑳 := by
  have hT (x : Site L) (v : Wave (Space I (Site L))) :
      ∑ k, ‖𝔇 x k v‖^2 ≤ ε^2*(1/a₀*‖v‖^2) :=
    (moving (V:=𝔙) hd hw ht htr ht' hL hg he hβ ha (by positivity : 0 ≤ 1/a₀*‖v‖^2)
      hz b i j l f U v x q (fun y => Alder.restricted hd hf y v)).trans
      (mul_le_mul_of_nonneg_right hp (by positivity))
  have hs := Alder.small hd hu h₀ hT
  have h₁ : 4*a₀*Relay.energy d 𝕮 ψ ≤ volume L := triple_budget hd hc₀ hf hi hl hu
  have h₂ := mul_le_mul_of_nonneg_left (rear_le hε hε' h₁ hs h₀) h₀.le
  have h₃ : distance d a₀ i₀ P 𝑨 𝕮 ψ ≤ 10^15*𝒟 + 48*a₀*𝑳 :=
    Olive.lift hd hc₀ hf hi hl h hu hσ
  have h₄ := distance_add (T:=𝑨) (V:=𝕮) (V':=𝔇) (P:=P) (d:=d) (a₀:=a₀) (i₀:=i₀) (ψ:=ψ)
  have hv := volume_pos L
  have h₅ := mul_le_mul_of_nonneg_right (show ε^2 ≤ ε by nlinarith only [hε,hε'])
    (by positivity : 0 ≤ a₀*volume L)
  unfold combine
  linarith only [h₂,h₃,h₄,h₅,mul_le_mul_of_nonneg_left hs h₀.le,
    show 0 ≤ ε*a₀*volume L by positivity]

end Olive
end Moat
