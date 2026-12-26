module

public import Moat.BirchDepletion
public import Moat.BirchFunds

/-! # Estimates of the two costs that use the primary and secondary sampler lists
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

set_option exponentiation.threshold 6000
local notation "𝛅" => (x^1601+x^4000/t₀^2)
local notation "𝛂" => ((102*z.d*L)^2*x^1601)
local notation "𝛋" => (2*β^2*𝛅)
local notation "𝛌" => (Sap.highCost z*(2*g₀))
local notation "𝑮" => (x^4000/t₀^2)
local notation "𝜆" => (12*B*(2*g₀))
local notation "𝑅" => (g₀*𝑉)

theorem secondary (hs : Mesh L z) (p : 𝒑) (hv : z.p+16*z.s ≤ v) (hv' : v ≤ 1/1600)
    (htune : Mica.Tune L z η ρ Δ H₀) (hψ : State .hard N ψ) (hn : (N:ℝ) ≤ 2*𝑅) :
    ∑ k, Spectral.mass ψ (bothAxes 𝒬 k) ≤ 𝛌*𝑉 := by
  have hp : 0 ≤ Sap.highCost z := by
    have hα := hs.grid.angle
    have hε := hs.eps
    unfold Sap.highCost Tariff.checkCost
    positivity
  refine (Sap.high_mass hs p htune (frames hs p hv hv').1 hψ).trans ?_
  exact (mul_le_mul_of_nonneg_left hn hp).trans_eq (by ring)

theorem back_load (hs : Mesh L z) (p : 𝒑)
    (hW : ((𝒲).card:ℝ) ≤ B*(𝒵).card) (hB : 0 ≤ B)
    (hψ : State .hard N ψ) (hn : (N:ℝ) ≤ 2*𝑅) :
    ∑ k, Spectral.mass ψ (𝑼 k) ≤ 𝜆*𝑉 := by
  have hθ := hs.tip
  refine (Bower.load hψ (by positivity : 0 < z.θ/32) hs.ready 8 p.receiver.frame.pos
    p.receiver.pos hW hB (3*z.α) z.s w n).trans ?_
  exact (mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq (by ring)

theorem penalty (hs : Mesh L z) (p : 𝒑) (hv : z.p+16*z.s ≤ v) (hv' : v ≤ 1/1600)
    (htune : Mica.Tune L z η ρ Δ H₀) (ht : t₀ ≤ z.h₀) (ht₀ : 0 < t₀)
    (hψ : State .hard N ψ) (hx : 0 < x) (hx' : x ≤ 1/10^100)
    (hL₀ : 10^11 ≤ x^1198*L) (hN : (N:ℝ) ≤ 2*x^1600*𝑉) (he : kinetic ψ ≤ x^4000*𝑉)
    (hz : z.δ = x^404) (hz' : z.h₀ = x^1198) (hn : (N:ℝ) ≤ 2*𝑅)
    (hₙ : 0 < g₀) (hpen : 20000000^4*𝛋+t^2*(Axial.fee 10*(20000000^4*𝛌))+
      g₀*Aegis.price L z.d*x^1601 ≤ ε*g₀) :
    Axial.penalty 10 t 𝑬 (bothAxes 𝒬) ψ +
      g₀*Aegis.price L z.d*Spectral.occ ψ (univ \ 𝒮) ≤ ε*𝑅 := by
  have hi : ∑ o, Spectral.mass ψ (𝑬 o) ≤ 𝛋*𝑉 := by
    have hh := exposed hs p ht ht₀ hψ hx hx' hL₀ hN he hz β
    rwa [Furrow.shield,Axial.parts_mass p.axial] at hh
  have hq := secondary hs p hv hv' htune hψ hn
  have hg := outer hψ hx hx' hL₀ hN he hz hz'
  have hf : 0 ≤ Axial.fee 10 := by unfold Axial.fee; positivity
  have hc : 0 ≤ Aegis.price L z.d := by unfold Aegis.price; positivity
  rw [Axial.penalty]
  refine Birch.scale hpen (volume_pos L) ?_ ?_ ?_
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  · rw [mul_assoc (t^2),mul_assoc (Axial.fee 10),mul_assoc (20000000^4 : ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hq (by positivity)) hf) (sq_nonneg _)
  rw [mul_assoc (g₀*Aegis.price L z.d)]
  exact mul_le_mul_of_nonneg_left hg (by positivity)

theorem sum (hs : Mesh L z) (p : 𝒑) (hv : z.p+16*z.s ≤ v) (hv' : v ≤ 1/1600)
    (htune : Mica.Tune L z η ρ Δ H₀) (ht : t₀ ≤ z.h₀) (ht₀ : 0 < t₀)
    (hψ : State .hard N ψ) (hx : 0 < x) (hx' : x ≤ 1/10^100)
    (hL₀ : 10^11 ≤ x^1198*L) (hN : (N:ℝ) ≤ 2*x^1600*𝑉) (he : kinetic ψ ≤ x^4000*𝑉)
    (hz : z.δ = x^404) (hz' : z.h₀ = x^1198) (hn : (N:ℝ) ≤ 2*𝑅)
    (hₙ : 0 < g₀) (hbook : 𝛋+t^2*𝛌+g₀*𝛂 ≤ ε*g₀) :
    (∑ k, Spectral.mass ψ (𝖊 k))+t^2*(∑ k, Spectral.mass ψ (bothAxes 𝒬 k))+g₀*𝛺 ≤ ε*𝑅 := by
  refine Birch.scale hbook (volume_pos L) (exposed hs p ht ht₀ hψ hx hx' hL₀ hN he hz β) ?_ ?_
  · rw [mul_assoc (t^2)]
    exact mul_le_mul_of_nonneg_left (secondary hs p hv hv' htune hψ hn) (sq_nonneg _)
  rw [mul_assoc g₀,mul_assoc ((102*z.d*L)^2)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (outer hψ hx hx' hL₀ hN he hz hz') (sq_nonneg _)) hₙ.le

end Birch
end Moat
