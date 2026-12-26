module

public import Moat.BirchColumns
public import Moat.AlderExtra

/-! # Primary alignment and simultaneous bounds on the actual three trial observables
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Birch
open Moat.Chords Moat.Shear Moat.Spectral Moat.Across Moat.Quill Moat.Furrow
open Moat.Mirror Moat.Cloud Moat.Pane Moat.Receiver Moat.Escort
variable {L : ℕ} [NeZero L] {N n : ℕ} {Y : Finset (Site L)} {z : Size}
    {v R w A β β₀ t t₀ a a₀ g₀ b b₀ c r ε η ρ Δ H₀ : ℝ} {ψ : Wave (Site L)}
    {h₀ : 0 < g₀} {hc : 0 < c} {ha₀ : 0 < a₀}
local notation "𝑉" => volume L
local notation "𝒳" => part L z.u
local notation "𝒴" => Aperture.disk L z.p
local notation "𝒲" => Aperture.disk L (z.p+16*z.s)
local notation "𝒵" => pieces L z.s
local notation "𝒁" => pieces L (10*v)
local notation "𝒗" => pieces L v
local notation "𝑾" => pieces L (8*(10*v))
local notation "𝜎" => Vane.window 𝒳 8 𝒵 𝒴 𝒲
local notation "𝛘" => Roving.pad 𝒁 𝑾 (10*v)
local notation "𝒑" => Frames z v R 𝒗 Y 𝒵
local notation "𝔇" => (3*(z.p+16*z.s)+2*((8:ℕ):ℝ)*z.u)
local notation "𝒇" => Axial.core (L:=L) (z.θ/32) t₀
local notation "𝒈" => (Cedar.sleeve L (z.θ/32) z.u z.σ - 𝒇)
local notation "𝑼" => Bower.list 𝒳 8 𝒵 𝒴 𝒲 (z.θ/32) (3*z.α) z.s w n
local notation "𝑭" => Vane.far 𝒳 8 (3*z.α) (z.B*z.w/2)
local notation "𝓏" => Sap.capSize z t₀
local notation "𝑪" => Axial.clip 𝒗 (z.θ/32) t₀
local notation "𝖊" => Furrow.shield 𝒗 𝓏 β
local notation "𝖇" => Furrow.probe 𝒗 𝓏
local notation "𝜇" => Tray.distribution 𝒳 8
local notation "𝑸" => Vane.high 𝒳 8 (2*z.α) z.B z.w 𝒴 𝒲 𝜇 𝑭
local notation "𝒬" => Roving.grid 𝒁 𝑸
local notation "𝒮" => edges L (16*z.δ^2) z.h₀
local notation "𝒮₀" => edges L (16*z.δ^2) t₀
local notation "𝑰" => Fin 9
local notation "𝔅" => (288*(z.θ/32)*t₀)
local notation "𝔈" => Escort.price 𝑰 r (10*v) (3*z.σ) a₀ β₀
local notation "𝕯" => (Mirror.fee 𝑰 r * (Beacon.rowCost*(v*(3*z.σ)))/g₀ + 1/β^2)

local notation "𝑬" => (fun o k => β*Furrow.annulus L 𝓏 o k)
local notation "𝚼" => Aegis.front z.d r t (0:Fin 9) 1 2 3 4 5 𝑪 𝖊 𝒬 𝒇 𝒮 h₀ hc
local notation "𝚽" => Aegis.rear z.d r t (0:Fin 9) 1 2 3 4 5 𝑪 𝖊 𝒬 𝒇 𝒮 h₀ hc
local notation "𝔸" => Escort.send r β₀ b (6:Fin 9) 7 8 𝑾 𝒇 𝒈 𝑼 ha₀ 6 𝒇
local notation "𝔹" => Escort.send r β₀ b (6:Fin 9) 7 8 𝑾 𝒇 𝒈 𝑼 ha₀ 7 𝒈
local notation "𝚨" => carry 𝔸 𝚽
local notation "𝚩" => carry 𝔹 𝚽
local notation "𝔘" => Sill.give r (0:Fin 9) (groups 𝑪) 𝚨
local notation "𝔙" => combine 𝔸 𝔹 𝛘 Conduit.center 𝚽
local notation "𝔕" => Sap.rest r (0:Fin 9) 1 𝑪 𝖇 𝛘 𝚨 𝚩
local notation "𝔗" => Sap.full r (0:Fin 9) 1 𝑪 𝖇 𝚽
local notation "𝔉" => Sill.give r (1:Fin 9) 𝖇 𝚽
local notation "𝔽" => byAxis (Axial.Label L) 𝑸
local notation "𝛺" => ((102*z.d*L)^2*Spectral.occ ψ (univ \ 𝒮))
local notation "𝛹" => Aegis.main 𝑰 r 𝒮
local notation "𝕲" => (4*(Axial.fee 1/t^2+Mirror.fee 𝑰 r*b₀/g₀))
local notation "𝒁₀" => ((1+10*ε)/2*𝑉)
variable {B x ξ κ : ℝ}

set_option maxHeartbeats 1200000 in
theorem first (hs : Mesh L z) (p : 𝒑) (hv : z.p+16*z.s ≤ v)
    (hr : 1 < r) (ht : t₀ ≤ z.h₀) (ht₀ : 0 < t₀) (hL : 1 ≤ t₀*L)
    (hd : 20*z.δ ≤ z.θ/32) (hc₁ : Mirror.fee 𝑰 r*𝔅 ≤ c) :
    (∀ o y, idle r (𝔘 o y)) ∧ (∀ o y u, ‖𝔘 o y u‖ ≤ 1*‖u‖) ∧
    (∀ y, Ray.aligned (fun o => 𝔘 o y (record 𝑰 r ψ))) ∧
    Skein.single z.d 𝛹 (Stem.input r 𝔘 ψ) ≤ 2*(64*𝛺) := by
  have hf := Birch.fee hs ht ht₀ hL hd hr hc₁
  obtain ⟨hi,hb,hu,hv₀⟩ := Alder.first (δ:=z.d) (s:=t) (P:=𝑪) (e:=𝖊) (Q:=𝒬) (S:=𝒮) (h₀:=h₀) (hc:=hc)
    (β:=β₀) (b:=b) (f:=𝒇) (g:=𝒈) (U:=𝑼) (ha:=ha₀) (W:=𝑾) (ψ:=ψ)
    hr colors hf (by decide : (6:Fin 9) ≠ 7) (by decide : (6:Fin 9) ≠ 8)
    hs.step (scales hs p hv).1 left (Furrow.distinct (Sap.smaller hs ht) (Sap.smaller_frame p))
  refine ⟨hi,fun o y u => (hb o y u).trans_eq (one_mul _).symm,hu,hv₀.trans ?_⟩
  have hm := Spectral.occ_nonneg ψ (univ \ 𝒮)
  linarith only [show 0 ≤ 𝛺 by positivity]

set_option maxHeartbeats 1200000 in
theorem second (hs : Mesh L z) (p : 𝒑) (hv : z.p+16*z.s ≤ v) (hv' : v ≤ 1/1600)
    (hr : 1 < r) (ht : t₀ ≤ z.h₀) (ht₀ : 0 < t₀) (hL : 1 ≤ t₀*L)
    (hd : 20*z.δ ≤ z.θ/32) (hc₁ : Mirror.fee 𝑰 r*𝔅 ≤ c)
    (hβ : 0 < β) (hβ₀ : 0 < β₀) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hD : 𝕯 ≤ ε^2) (hE : 𝔈 ≤ ε^2) :
    (∀ o y, idle r (𝔗 o y)) ∧ (∀ o y u, ‖𝔗 o y u‖ ≤ 2*‖u‖) ∧
    (∀ o y, idle r (𝔕 o y)) ∧ (∀ o y u, ‖𝔕 o y u‖ ≤ 3*ε*‖u‖) := by
  obtain ⟨hZ,hW⟩ := frames hs p hv hv'
  obtain ⟨hs₁,hs₂,hs₃,hs₄,hg,he⟩ := support hs p hv ht
  have hf := Birch.fee hs ht ht₀ hL hd hr hc₁
  have hh := Birch.probe (h₀:=h₀) (hc:=hc) (t:=t) hs p ht hr hf hβ hD
  exact Alder.extra hr hW hs₁ hs₂ hs₃ hs₄ hg he hβ₀ hE hε
    (by decide : (6:Fin 9) ≠ 7) (by decide : (6:Fin 9) ≠ 8) hZ hε' left middle colors hf
    (Furrow.distinct (Sap.smaller hs ht) (Sap.smaller_frame p)) hh.1 hh.2

set_option maxHeartbeats 800000 in
theorem exchange (hs : Mesh L z) (p : 𝒑) (hv : z.p+16*z.s ≤ v) (hv' : v ≤ 1/1600)
    (m : Site L → ℝ) (ψ : Wave (Site L)) :
    Sill.target 𝜎 r m (𝔘+𝔕) ψ =
      Sill.target 𝜎 r m (Thicket.applied r β₀ b (6:Fin 9) 7 8 𝑾 𝒇 𝒈 𝑼 ha₀ 𝔗) ψ :=
  Sap.raw left middle (full hs p hv hv') r β₀ b 𝑾 𝒇 𝒈 𝑼 ha₀ 𝑪 𝖇 𝚽 m ψ

end Birch
end Moat
