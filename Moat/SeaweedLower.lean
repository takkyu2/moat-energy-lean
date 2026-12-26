module

public import Moat.SeaweedOuter
public import Moat.ElmLower

/-! # Finite-box contact estimate with the residual kept explicit
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Seaweed

open Moat.Birch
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
    h' z.u τ (z.B*z.w/4) (3*z.σ) (Moat.kinetic ψ)
local notation "𝑳" => (Mica.leading η/z.w)
local notation "𝒀" => ((1+z.ε)^3*(Mica.price a z.w η*z.w))
local notation "𝑨" => (1+z.ε)
variable {φ : Momentum → ℝ} {C₁ r₁ : ℝ}
    {T₁ : Skein.Input L (Bool × Axial.Label L) (Wave (Space 𝑰 (Site L)))}
local notation "𝓑" => (Tansy.major z C₁)
local notation "𝓖" => (Azalea.small a r z.d (Tansy.minor z C₁) T₁)

variable {W₁₀ W₁₁ : Type} [Fintype W₁₀] [Fintype W₁₁] {b₁₁ M₁₁ : ℝ}
    {J₀ : Skein.Symbol L W₁₀} {T₀ : Skein.Input L W₁₀ (Wave (Space 𝑰 (Site L)))}
    {G₁₁ : Verbena.Symbol L W₁₁} {Q₁ : Verbena.Input L W₁₁ (Wave (Space 𝑰 (Site L)))}
    {P₁ : Site L → Site L → Site L → Wave (Space 𝑰 (Site L))}
local notation "𝓝₁" => (Ginkgo.transport r (0:𝑰) (Rowan.low 𝒮) P₁)
local notation "𝔗₁₁" => (Hemp.send r (0:𝑰) 𝒮 P₁)
local notation "𝑨₁₁" => (Ginkgo.send (fun _ _ => 1) P₁)

local notation "𝓓" => (2*(b₁₁+(Quill.returnCost z 𝑨+𝓑)))
local notation "𝓗" => (Verbena.lossFactor a*Verbena.remainder h z.d (Quill.directCost z) 𝓓 M₁₁
  𝛹 (Stem.input r 𝔘 ψ) (Azalea.append T₀ (Azalea.append (Flux.incoming r 𝔙 ψ) T₁)) Q₁)
variable {P₀ M₁ : ℝ}

variable {b₁₅ A₁₅ G₁₅ J₁₅ : ℝ} {D₁₅ : Site L → Wave (Site L)}
local notation "𝓥₁" => Bramble.bare z 𝒗 Y 𝒵 (Flux.incoming r 𝔙 ψ)
local notation "𝓥₂" => Seaweed.added z 𝒗 C₁ φ T₁
local notation "𝓕" => (Seaweed.price r b₁₅ A₁₅ G₁₅ (z.B*z.w) J₁₅ 𝓗 (K*𝒁₀ + r^2*M₁ + 𝓗)
    𝓖 (Nettle.expense b₁₅ ψ D₁₅) (Truncated.cost a ψ))
local notation "𝓣₁" => (Floret.main C₁ φ T₁ r z 𝒗 Y 𝒵 𝔙 ψ)
local notation "𝑹" => (𝓕 + √(Furrow.direct L N z r ((3*ε)^2) 𝑳 * Moat.kinetic ψ) + √𝕲*𝓚)
set_option maxHeartbeats 4200000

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

theorem lower (hs : Mesh L z) (p : 𝒑) (hv : z.p+16*z.s ≤ v) (hv' : v ≤ 1/1600)
    (hr : 1 < r) (hr' : r ≤ 2) (ht : t₀ ≤ z.h₀) (ht₀ : 0 < t₀) (hL : 1 ≤ t₀*L)
    (hd : 20*z.δ ≤ z.θ/32) (hc₁ : Mirror.fee 𝑰 r*𝔅 ≤ c)
    (htune : Mica.Tune L z η ρ Δ H₀)
    (hψ : State .hard N ψ) (hx : 0 < x) (hx' : x ≤ 1/10^100)
    (hL₀ : 10^11 ≤ x^1198*L) (hN : (N:ℝ) ≤ 2*x^1600*𝑉) (he : Moat.kinetic ψ ≤ x^4000*𝑉)
    (hz : z.δ = x^404) (hz' : z.h₀ = x^1198) (hn : (N:ℝ) ≤ 2*𝑅)
    (hε : 0 < ε) (hε' : ε ≤ 1)
    (hβ : 0 < β) (hβ₀ : 0 < β₀) (hD : 𝕯 ≤ ε^2) (hE : 𝔈 ≤ ε^2)
    (hn₁ : (N:ℝ) ≤ (1+ε)*𝑅) (hbook : 𝛋+t^2*𝛌+g₀*𝛂 ≤ ε*g₀)
    (ha : 0 ≤ a) (hl : 0 < log (1/z.w)) (hb₀ : 0 ≤ b₀)
    (hY : 𝒀 ≤ log (1/z.w)*b₀) (ht' : 0 < t)
    (hh : 0 < h) (hh' : h ≤ 1) (hk : 0 ≤ K)
    (h₁ : r*((1+a*(z.B*z.w)^2)*𝑳) ≤ K)
    (h₂ : r^2*P₀ ≤ K*g₀)
    (hd₁ : Offset.Tame C₁ φ)
    (hθ₁ : z.θ ≤ 1/16) (hσ₁ : z.σ ≤ z.θ^2) (hb₂ : z.σ < z.w/(32*C₁)) (hw₁ : 8*(C₁*z.w) ≤ 1/2)
    (hc₁₁ : Rowan.Clear 𝒮 P₁) (hs₁₁ : ∀ k u p, P₁ k u p ≠ 0 → z.σ^2 ≤ Chords.height u^2)
    (hg₁₁ : Skein.Off 𝒮 𝓝₁)
    (hJ₁₁ : Skein.Wide z.d b₁₁ 8 J₀) (hG₁₁ : Verbena.Wide z.d M₁₁ 12 G₁₁)
    (hT₁₁ : Skein.build J₀ T₀ = Skein.bulk (PairLog.coefficient z.σ 𝔗₁₁))
    (hg₂₂ : Verbena.build G₁₁ Q₁ = Verbena.bulk (Ginkgo.coeff z.σ 𝑨₁₁))
    (hprice : PairLog.weighted a z.σ (𝔗₁₁+𝓣₁) + r*Ginkgo.weightedSum a z.σ 𝑨₁₁ ≤
      P₀*Relay.energy r 𝔙 ψ + M₁)
    (hb₁₅ : 0 < b₁₅) (h₁₅ : fit r z.σ 𝒮 D₁₅ 𝓥₁ A₁₅ G₁₅)
    (h₂₅ : excess r z.σ (𝔗₁₁+𝓥₂) 𝑨₁₁ ≤ J₁₅)
    (hp₀ : 𝒯) (hτ : τ ≤ z.σ) (hb : 12 ≤ z.B)
    (hκ : 1 ≤ κ) (htR : z.t ≤ R) (hR : R ≤ κ^2*z.t) (ht₁ : z.t ≤ 1/100)
    (hE₀ : 0 ≤ E) (hn₀ : Patchwork.bound N ψ h' E)
    (hW : ((𝒲).card:ℝ) ≤ B*(𝒵).card) (hB : 0 ≤ B)
    (hc₂ : c ≤ ε*g₀) (ha₁ : Mirror.fee 𝑰 r*𝔅 ≤ a₀) (ha₂ : r*𝔅 ≤ g₀)
    (hD₀ : 𝛅 ≤ ε*g₀) (hT : a₀+β₀^2*𝑮+b^2*𝜆 ≤ ε^2*g₀)
    (hpen : 20000000^4*𝛋+t^2*(Axial.fee 10*(20000000^4*𝛌))+
      g₀*Aegis.price L z.d*x^1601 ≤ ε*g₀)
    (hb₁ : 0 < b) (he₁ : Moat.kinetic ψ ≤ m^2*N) (hj : 3 ≤ 4^j*m)
    (pg : Thicket.Grid (z.θ/32) (3*z.α) n) (hp : 𝑷)
    (hgap : 100*(z.p+16*z.s) ≤ 8*(z.θ/32))
    (sc : 𝔖) (hn₂ : (N:ℝ) ≤ ν^2*𝑉)
    (hlocal : 𝛂 ≤ 1) (hj₀ : (j₀:ℝ)+1 ≤ J₁)
    (p₀ : 𝔐) (hA : 64*A ≤ 1/1000) (htN : (N:ℝ) ≤ 𝑎*𝑉)
    (hν : ν ≤ 1) (hn₃ : (1-ε)*𝑅 ≤ N) :
    𝑅/2 ≤ 𝑹+30*ε*𝑅+𝚪 := by
  have hw := Birch.witness (h₀:=h₀) (hc:=hc) (ha₀:=ha₀) hs p hv hv' hr ht ht₀ hL hd hc₁ htune hψ hx hx' hL₀ hN he hz hz' hn hε hε' hβ hβ₀ hD hE
    hW hB hc₂ ha₁ ha₂ hD₀ hT hpen hb₁ he₁ hj pg hp hgap sc hn₂ hlocal hj₀ p₀ hA htN hν hn₃
  have hr₀ := Seaweed.outer (h₀:=h₀) (hc:=hc) (ha₀:=ha₀) (n:=n) (w:=w) (b:=b)
    hs p hv hv' hr hr' ht ht₀ hL hd hc₁ htune hψ hx hx' hL₀ hN he hz hz' hn hε hε' hβ hβ₀ hD hE hn₁ hbook
    ha hl hb₀ hY ht' hh hh' hk h₁ h₂ hd₁ hθ₁ hσ₁ hb₂ hw₁
    hc₁₁ hs₁₁ hg₁₁ hJ₁₁ hG₁₁ hT₁₁ hg₂₂ hprice hb₁₅ h₁₅ h₂₅ hp₀ hτ hb hκ htR hR ht₁ hE₀ hn₀
  exact hw.trans (add_le_add (add_le_add hr₀ le_rfl) le_rfl)

end Seaweed
end Moat
