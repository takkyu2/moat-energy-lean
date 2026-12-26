module

public import Moat.SapHigh
public import Moat.SapCore
public import Moat.SapShield
public import Moat.BowerList
public import Moat.AlderFront

/-! # Joint choices for nine labels and three nested spatial frames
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

theorem colors : Aegis.Colors (0 : Fin 9) 1 2 3 4 5 :=
  ⟨⟨by decide,by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide,by decide,by decide⟩


theorem left : Clear (0 : Fin 9) 6 7 8 := ⟨by decide,by decide,by decide⟩
theorem middle : Clear (1 : Fin 9) 6 7 8 := ⟨by decide,by decide,by decide⟩
theorem right : Clear (2 : Fin 9) 6 7 8 := ⟨by decide,by decide,by decide⟩

theorem room (hs : Mesh L z) (p : 𝒑) (hv : z.p+16*z.s ≤ v) :
    20 ≤ v*L ∧ 3*z.σ ≤ v ∧ 2*z.u ≤ v := by
  have he : 20*z.σ ≤ v := by
    linarith only [headroom hs p,p.second,hv,p.receiver.wide,hs.narrow]
  have hh := hs.shift
  norm_num at hh
  exact ⟨by linarith only [hs.large,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg L)],
    by linarith only [he,hs.narrow], by linarith only [hh,he,hs.move]⟩

theorem scales (hs : Mesh L z) (p : 𝒑) (hv : z.p+16*z.s ≤ v) :
    1 ≤ z.d*L ∧ 128/(10*v*L) ≤ z.d ∧ 1/(v*L) ≤ z.d := by
  have hd := hs.step
  have hm := hs.smooth
  have hv₁ := p.axial.1
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (room hs p hv).2.2 (Nat.cast_nonneg L)) hd.le
  have hb := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hs.top (Nat.cast_nonneg L)) hd.le
  exact ⟨by linarith only [hm,hb],
    (div_le_iff₀ (by positivity)).mpr (by linarith only [hm,hh]),
    (div_le_iff₀ (by positivity)).mpr (by linarith only [hm,hh])⟩

theorem frames (hs : Mesh L z) (p : 𝒑) (hv : z.p+16*z.s ≤ v) (hv' : v ≤ 1/1600) :
    Frame (10*v) 𝒁 ∧ Admissible (8*(10*v)) 𝑾 := by
  have hp := p.axial.1
  have hl := (room hs p hv).1
  exact ⟨Pane.frame (by positivity) (by linarith) (by linarith only [hl]),
    Cloud.admissible (by positivity) (by linarith) (by linarith only [hl])⟩

theorem wide (hs : Mesh L z) (p : 𝒑) (hv : z.p+16*z.s ≤ v) :
    2*𝔇+28*v ≤ 4*(10*v) ∧ 2*(z.p+16*z.s)+4*(8:ℕ)*z.u ≤ 10*v := by
  have hh := hs.shift
  have hl := (room hs p hv).2.1
  norm_num at hh ⊢
  constructor <;> linarith only [hv,hh,hl,hs.narrow]

theorem flat (hs : Mesh L z) (p : 𝒑) (hv : z.p+16*z.s ≤ v) (hv' : v ≤ 1/1600) :
    ∀ k, gap k 0 ≤ 2*(4*(10*v)) → 𝛘 k = 1 :=
  Roving.plateau (frames hs p hv hv').1 (frames hs p hv hv').2

theorem full (hs : Mesh L z) (p : 𝒑) (hv : z.p+16*z.s ≤ v) (hv' : v ≤ 1/1600) :
    ∀ k, 𝜎 k ≠ 0 → 𝛘 k = 1 :=
  fun _ hk => flat hs p hv hv' _ (by linarith only [Sap.near hs p hk,(wide hs p hv).1,p.axial.1])

end Birch
end Moat
