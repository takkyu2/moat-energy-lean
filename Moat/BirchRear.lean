module

public import Moat.BirchColumns
public import Moat.AlderList
public import Moat.AlderMoments

/-! # Uniform second moments and creation bound on the common secondary channel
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

theorem idle_rear (x : Site L) (k : Bool × Axial.Label L) : idle r (𝔙 x k) :=
  combine_idle (send_idle r β₀ b (6:Fin 9) 7 8 𝑾 𝒇 𝒈 𝑼 ha₀ 6 𝒇)
    (send_idle r β₀ b (6:Fin 9) 7 8 𝑾 𝒇 𝒈 𝑼 ha₀ 7 𝒈)
    (Aegis.idle_both z.d r t (0:Fin 9) 1 2 3 4 5 𝑪 𝖊 𝒬 𝒇 𝒮 h₀ hc).2 𝛘 Conduit.center x k

set_option maxHeartbeats 1200000 in
theorem moments (hs : Mesh L z) (p : 𝒑) (hv : z.p+16*z.s ≤ v) (hv' : v ≤ 1/1600)
    (hr : 1 < r) (ht : t₀ ≤ z.h₀) (ht₀ : 0 < t₀) (hL : 1 ≤ t₀*L)
    (hd : 20*z.δ ≤ z.θ/32) (hc₁ : Mirror.fee 𝑰 r*𝔅 ≤ c)
    (hβ₀ : 0 < β₀) (hE : 𝔈 ≤ 1) :
    Skein.single z.d 𝛹 (Flux.incoming r 𝔙 ψ) ≤ 1/g₀*(64*𝛺) ∧
    Skein.pair z.d 𝛹 (Flux.incoming r 𝔙 ψ) ≤ (2+2*(Mirror.fee 𝑰 r/2)^2)/g₀*(64*𝛺) := by
  obtain ⟨hZ,hW⟩ := frames hs p hv hv'
  obtain ⟨hs₁,hs₂,hs₃,hs₄,hg,he⟩ := support hs p hv ht
  have hf := Birch.fee hs ht ht₀ hL hd hr hc₁
  exact Alder.moments hr hW hs₁ hs₂ hs₃ hs₄ hg he hβ₀ hE
    (by decide : (6:Fin 9) ≠ 7) (by decide : (6:Fin 9) ≠ 8) hZ hs.step (scales hs p hv).2.1 (scales hs p hv).1 colors hf

theorem positive (hr : 1 < r) (ht' : 0 < t) (hb₀ : 0 ≤ b₀) (hg : 0 < g₀) :
    0 < 𝕲 := by
  have hh := Mirror.fee_pos 𝑰 hr
  have he : 0 < Axial.fee 1 := by norm_num [Axial.fee,Axial.extent]
  positivity

set_option maxHeartbeats 1200000 in
theorem upper (hs : Mesh L z) (p : 𝒑) (hv : z.p+16*z.s ≤ v) (hv' : v ≤ 1/1600)
    (hr : 1 < r) (ht : t₀ ≤ z.h₀) (ht₀ : 0 < t₀) (hL : 1 ≤ t₀*L)
    (hd : 20*z.δ ≤ z.θ/32) (hc₁ : Mirror.fee 𝑰 r*𝔅 ≤ c)
    (hβ₀ : 0 < β₀) (hE : 𝔈 ≤ 1)
    (htune : Mica.Tune L z η ρ Δ H₀) (ha : 0 ≤ a) (hl : 0 < log (1/z.w))
    (hb₀ : 0 ≤ b₀) (hY : (1+z.ε)^3*(Mica.price a z.w η*z.w) ≤ log (1/z.w)*b₀)
    (ht' : 0 < t)
    (x : Site L) (u : Wave (Space 𝑰 (Site L))) :
    ∑ k, ‖Relay.privateList r 2 𝔽 𝔙 x k u‖^2 ≤ 𝕲*‖u‖^2 := by
  obtain ⟨hZ,hW⟩ := frames hs p hv hv'
  obtain ⟨hs₁,hs₂,hs₃,hs₄,hg,he⟩ := support hs p hv ht
  have hf := Birch.fee hs ht ht₀ hL hd hr hc₁
  exact Alder.list_bound hr hW hs₁ hs₂ hs₃ hs₄ hg he hβ₀ hE
    (by decide : (6:Fin 9) ≠ 7) (by decide : (6:Fin 9) ≠ 8) hZ
    (by unfold Axial.extent; linarith only [hv']) (by linarith only [(room hs p hv).1])
    (Sap.high_narrow hs (wide hs p hv).2) hb₀ (Sap.high_area hs p htune ha hl hY)
    ht' right hf x u

end Birch
end Moat
