module

public import Moat.BirchSignal
public import Moat.JuniperWitness

/-! # The matching signal for the same nine-label test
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

variable {h h' K τ E : ℝ} {j₁ n₀ m₁ : ℕ}
local notation "𝒯" => Trellis.Widths L h' z.u τ (z.B*z.w/4) (3*z.σ) z.t j₁ n₀ m₁
local notation "𝓚" => Trellis.charge L N j₁ n₀ m₁ (2*z.α) (1+z.ε) Conduit.frameBudget κ E z.t
    h' z.u τ (z.B*z.w/4) (3*z.σ) (kinetic ψ)
local notation "𝑳" => (Mica.leading η/z.w)
local notation "𝒀" => ((1+z.ε)^3*(Mica.price a z.w η*z.w))
local notation "𝑨" => (1+z.ε)
local notation "𝖆" => Quill.tails a r h g₀ (Quill.directCost z) (Quill.returnCost z 𝑨) (Mirror.fee 𝑰 r/2)
local notation "𝓕" => (√(K*𝒁₀ + 𝖆*(64*𝛺)) * √(Truncated.cost a ψ))
local notation "𝑹" => (𝓕 + √(Furrow.direct L N z r ((3*ε)^2) 𝑳 * kinetic ψ) + √𝕲*𝓚)

variable {j j₀ : ℕ} {E₁ R₁ y m ν D₁ G₁ K₁ J₁ : ℝ}
local notation "𝑷" => Cedar.Bands L (z.θ/32) z.s z.u z.σ w z.d E₁ R₁
    (x^404) (x^1198) y m (3*z.α)
local notation "𝔖" => Frost.Scales 𝑰 j (z.θ/32) z.s w z.σ (3*z.α) ν D₁ r a₀ b B G₁ K₁
local notation "𝔐" => Meadow.Region L N j₀ (x^404) (z.θ/32) A t₀ z.s (z.p+16*z.s)
local notation "𝑎" => (z.B*z.w/4)
local notation "𝚫" => (2*((8:ℕ):ℝ)*z.u)
local notation "𝑱" => Juniper.error x ν J₁ (z.θ/32) A t₀ z.s 𝑎 (3*z.α) 𝚫
local notation "𝑭₁" => Frost.amount z.s w m ν D₁ G₁ K₁
local notation "𝚪" => ((𝑱+4*n*𝑭₁)*𝑉)

set_option maxHeartbeats 2400000 in
theorem witness (hs : Mesh L z) (p : 𝒑) (hv : z.p+16*z.s ≤ v) (hv' : v ≤ 1/1600)
    (hr : 1 < r) (ht : t₀ ≤ z.h₀) (ht₀ : 0 < t₀) (hL : 1 ≤ t₀*L)
    (hd : 20*z.δ ≤ z.θ/32) (hc₁ : Mirror.fee 𝑰 r*𝔅 ≤ c)
    (htune : Mica.Tune L z η ρ Δ H₀)
    (hψ : State .hard N ψ) (hx : 0 < x) (hx' : x ≤ 1/10^100)
    (hL₀ : 10^11 ≤ x^1198*L) (hN : (N:ℝ) ≤ 2*x^1600*𝑉) (he : kinetic ψ ≤ x^4000*𝑉)
    (hz : z.δ = x^404) (hz' : z.h₀ = x^1198) (hn : (N:ℝ) ≤ 2*𝑅)
    (hε : 0 < ε) (hε' : ε ≤ 1)
    (hβ : 0 < β) (hβ₀ : 0 < β₀) (hD : 𝕯 ≤ ε^2) (hE : 𝔈 ≤ ε^2)
    (hW : ((𝒲).card:ℝ) ≤ B*(𝒵).card) (hB : 0 ≤ B)
    (hc₂ : c ≤ ε*g₀) (ha₁ : Mirror.fee 𝑰 r*𝔅 ≤ a₀) (ha₂ : r*𝔅 ≤ g₀)
    (hD₀ : 𝛅 ≤ ε*g₀) (hT : a₀+β₀^2*𝑮+b^2*𝜆 ≤ ε^2*g₀)
    (hpen : 20000000^4*𝛋+t^2*(Axial.fee 10*(20000000^4*𝛌))+
      g₀*Aegis.price L z.d*x^1601 ≤ ε*g₀)
    (hb₁ : 0 < b) (he₁ : kinetic ψ ≤ m^2*N) (hj : 3 ≤ 4^j*m)
    (pg : Thicket.Grid (z.θ/32) (3*z.α) n) (hp : 𝑷)
    (hgap : 100*(z.p+16*z.s) ≤ 8*(z.θ/32))
    (sc : 𝔖) (hn₂ : (N:ℝ) ≤ ν^2*𝑉)
    (hlocal : 𝛂 ≤ 1) (hj₀ : (j₀:ℝ)+1 ≤ J₁)
    (p₀ : 𝔐) (hA : 64*A ≤ 1/1000) (htN : (N:ℝ) ≤ 𝑎*𝑉)
    (hν : ν ≤ 1) (hn₃ : (1-ε)*𝑅 ≤ N) :
    𝑅/2 ≤ |Sill.target 𝜎 r 𝑭 (𝔘+𝔕) ψ|+30*ε*𝑅+𝚪 := by
  obtain ⟨hi₁,ht₁,_,_⟩ := Birch.first (h₀:=h₀) (hc:=hc) (t:=t) (β:=β) (ha₀:=ha₀) (b:=b) (β₀:=β₀) (n:=n) (w:=w) (ψ:=ψ)
    hs p hv hr ht ht₀ hL hd hc₁
  obtain ⟨hi,hT₀,hi₂,ht₂⟩ := Birch.second (h₀:=h₀) (hc:=hc) (ha₀:=ha₀) (b:=b) (n:=n) (w:=w) hs p hv hv' hr ht ht₀ hL hd hc₁ hβ hβ₀ hε hε' hD hE
  have hread := Birch.signal (h₀:=h₀) (hc:=hc) (ha₀:=ha₀) (n:=n) (w:=w) hs p hv hv' hr ht ht₀ hL hd hc₁ htune hψ hx hx' hL₀ hN he hz hz' hn hε hε'
    hW hB hc₂ ha₁ ha₂ hD₀ hT hpen
  have ht₁' : 0 < 𝑎 := by
    have hB₁ : 0 < z.B := by linarith only [p.band]
    have := hs.width
    positivity
  have ht₂' : 𝚫 ≤ 𝑎 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
    linarith only [hs.shift,hs.inner,mul_le_mul_of_nonneg_right p.band hs.width.le]
  have hL₁ : 1 ≤ 𝑎*L := hs.large.trans
    (mul_le_mul_of_nonneg_right (by
      linarith only [hs.inner,mul_le_mul_of_nonneg_right p.band hs.width.le] : z.σ ≤ 𝑎)
      (Nat.cast_nonneg _))
  have ht₃' : 𝑎 ≤ z.s := by linarith only [p.width,p.second,hs.low]
  have hV := volume_pos L
  have eq := Birch.exchange (h₀:=h₀) (hc:=hc) (t:=t) (β:=β) (ha₀:=ha₀) (b:=b) (β₀:=β₀) (n:=n) (w:=w) (r:=r) (t₀:=t₀) hs p hv hv'
  have hh := Juniper.witness p.receiver hW hB hr ha₀ hb₁ hψ he₁ hj pg hp
    hi hT₀ (fun f => eq f ψ) hgap sc hn₂ hx hx' hL₀ hN he hlocal hj₀ p₀ hA
    ht₁' ht₂' hL₁ htN ht₃' hν hε hε' (by positivity : 0 ≤ 𝑅) hn₃ hn
    hi₁ ht₁ hi₂ ht₂ hread
  rw [show 2*𝑎 = z.B*z.w/2 by ring] at hh
  exact hh

end Birch
end Moat
