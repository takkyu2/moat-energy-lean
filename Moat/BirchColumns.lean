module

public import Moat.BirchFrame

/-! # Concrete bounds for the first column, the displaced annulus and the probe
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

theorem area (hs : Mesh L z) (ht : t₀ ≤ z.h₀) (ht₀ : 0 < t₀)
    (hL : 1 ≤ t₀*L) (hd : 20*z.δ ≤ z.θ/32) : Spectral.area 𝒇 ≤ 𝔅*𝑉 := by
  have he : z.δ ≤ z.θ/32 := by linarith only [hd,hs.concentration]
  exact Axial.area_core (by have := hs.tip; positivity) (Sap.angle_cap hs) ht₀
    (ht.trans (hs.thin.trans (pow_le_pow_left₀ hs.concentration.le he 2))) hL

theorem fee (hs : Mesh L z) (ht : t₀ ≤ z.h₀) (ht₀ : 0 < t₀)
    (hL : 1 ≤ t₀*L) (hd : 20*z.δ ≤ z.θ/32)
    (hr : 1 < r) (hf : Mirror.fee 𝑰 r*𝔅 ≤ c) :
    Mirror.fee 𝑰 r*(Spectral.area 𝒇/𝑉) ≤ c :=
  (mul_le_mul_of_nonneg_left ((div_le_iff₀ (volume_pos L)).mpr (area hs ht ht₀ hL hd))
    (Mirror.fee_pos 𝑰 hr).le).trans hf

theorem support (hs : Mesh L z) (p : 𝒑) (hv : z.p+16*z.s ≤ v)
    (ht : t₀ ≤ z.h₀) :
    0 < 3*z.σ ∧ 3*z.σ ≤ 8*(10*v) ∧ 3*z.σ ≤ 1/100 ∧ 1 ≤ 3*z.σ*L ∧
    (∀ k, |𝒈 k| ≤ 1) ∧ ∀ k, 𝒈 k ≠ 0 → k ∈ shell L (3*z.σ) := by
  refine ⟨by have := hs.narrow; positivity,
    by linarith only [(room hs p hv).2.1,p.axial.1],Furrow.small hs,
    by linarith only [hs.large],fun k => ?_,fun k hk => mem_shell.mpr ((Sap.annulus hs ht k).2 hk).2⟩
  rw [abs_of_nonneg (Sap.annulus hs ht k).1.1]
  exact (Sap.annulus hs ht k).1.2

theorem probe (hs : Mesh L z) (p : 𝒑) (ht : t₀ ≤ z.h₀) (hr : 1 < r)
    (hf : Mirror.fee 𝑰 r*(Spectral.area 𝒇/𝑉) ≤ c) (hβ : 0 < β) (hD : 𝕯 ≤ ε^2) :
    (∀ o y, idle r (𝔉 o y)) ∧ (∀ o y x, ‖𝔉 o y x‖^2 ≤ ε^2*‖x‖^2) := by
  have hh := Sap.shield_bound (i:=(0:Fin 9)) (i₀:=1) (j:=2) (l:=3) (j₀:=4) (l₀:=5)
    (Q:=𝒬) (h₀:=h₀) (hc:=hc) (S:=𝒮) (t:=t)
    (Sap.smaller hs ht) (Sap.smaller_frame p) hr hf hβ
  exact ⟨hh.1,fun o y x => (hh.2 o y x).trans (mul_le_mul_of_nonneg_right hD (sq_nonneg _))⟩

end Birch
end Moat
