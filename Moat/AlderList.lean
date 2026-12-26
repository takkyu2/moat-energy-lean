module

public import Moat.AlderLocal
public import Moat.AegisRoving

/-! # Creation bound for the combined rear list with the full spatial guard
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Alder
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
local notation "𝒵" => pieces L r
local notation "𝑸" => Roving.grid 𝒵 Q
local notation "𝑾" => Aegis.rear δ d s i₀ i₁ i₂ i₃ i₄ i₅ P e 𝑸 f₀ S h₀ hc
local notation "𝓥" => combine 𝔸 𝔹 (Roving.pad 𝒵 W r) q 𝑾
local notation "𝓖" => (Axial.fee 1/s^2+Mirror.fee I d*b₀/a₀)

theorem list_bound (hd : 1 < d) (hw : Admissible (8*r) W)
    (ht : 0 < t) (htr : t ≤ 8*r) (ht' : t ≤ 1/100) (hL : 1 ≤ t*L)
    (hg : ∀ k, |g k| ≤ 1) (he : ∀ k, g k ≠ 0 → k ∈ shell L t)
    (hβ : 0 < β) (hp : 𝑮 ≤ 1)
    (hi : i ≠ j) (hl : i ≠ l)
    (hz : Frame r 𝒵) (hR : Axial.extent 1*r ≤ 1/2) (hL₀ : 1 ≤ r*L)
    (hn : Axial.Narrow r (bothAxes Q)) (hb₀ : 0 ≤ b₀)
    (hQ : ∀ o, ∑ j, area (Q o j) ≤ b₀*volume L)
    (hs : 0 < s) (h₂ : Clear i₂ i j l) (hf : Mirror.fee I d*(area f₀/volume L) ≤ c₀)
    (x : Site L) (v : Wave (Space I (Site L))) :
    ∑ k, ‖Relay.privateList d i₂ (byAxis K Q) 𝓥 x k v‖^2 ≤ 4*𝓖*‖v‖^2 := by
  have hp₀ := Mirror.fee_pos I hd
  have ht₀ : 0 ≤ Axial.fee 1 := by norm_num [Axial.fee,Axial.extent]
  have hV := Aegis.shifted (d:=δ) (i:=i₀) (o:=i₁) (j:=i₂) (l:=i₃) (m:=i₄) (n:=i₅)
    (S:=S) (ha:=h₀) (hc:=hc) (P:=P) (e:=e) hd hs hz hR hL₀ hn hb₀ hQ hf x
  have h₁ := hV x v
  simp only [Valve.brick_self hz.pos,norm_one,one_pow,one_mul] at h₁
  have h₂' := moving_up (Z:=𝒵) (V:=𝑾) (Q:=Q)
    hd hw ht htr ht' hL hg he hβ ha (by positivity : 0 ≤ 𝓖*‖v‖^2)
    b h₂.hi h₂.hj h₂.hl f U v x q (fun y => hV y v)
  rw [mul_assoc]
  exact add_up i₂ d x v ((carry_up h₂ hi hl d β b W f g U ha Q 𝑾 x v).trans h₁)
    (h₂'.trans (mul_le_of_le_one_left (by positivity) hp))

end Alder
end Moat
