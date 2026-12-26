module

public import Moat.SeaweedFinite
public import Moat.GorseResult

/-! # A canonical contact test with the bare trace and two residuals
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Seaweed

open Moat.Myrtle Moat.Shear Moat.EdgeMask
open Moat.Laurel Moat.Ruler
open Moat.Quill Moat.Chords Moat.Spectral Moat.Cloud Moat.Pane Moat.Aperture
variable {L N : ℕ} {x y θ p : ℝ}
local notation "𝒛" => sizes L x y θ p
local notation "𝒔" => (x^800*y^(1000000000:ℤ))
local notation "𝒗" => (p+16*𝒔)
local notation "𝑽" => volume L
local notation "𝒁" => pieces L 𝒔
local notation "𝒆" => (y^(-8:ℤ))
local notation "𝒘" => (x^800/y)
local notation "𝛂" => (y^(-100000:ℤ))
local notation "𝒅" => (x^400*y^(-1000:ℤ))
local notation "𝛔" => (x^800*y^(-2000000000:ℤ))
local notation "𝒖" => (x^800*y^(-2500000000:ℤ))
local notation "𝒃" => (y^(10000000:ℤ))
local notation "𝒕" => (x^1200*y^(400:ℤ))
local notation "𝜈" => (2*x^800)
local notation "𝒎" => (2*x^1200)
local notation "𝒏" => x^1600
set_option exponentiation.threshold 6000

local notation "𝑱" => ⌈y^4⌉₊
local notation "𝒂" => (𝒃*𝒘/4)
local notation "𝝉" => (16*𝒖)
local notation "𝑨" => (x^400*y^(200:ℤ))
local notation "𝑹" => (𝒏*𝑽)
set_option maxHeartbeats 600000
local notation "𝒓" => (1+𝒆)
local notation "𝒄" => (𝒏*y^(-20:ℤ))
local notation "𝒂₀" => (𝒏*y^(-32:ℤ))
local notation "𝒃₁" => (y^(-100:ℤ))
local notation "𝜷" => (y^(20:ℤ))
local notation "𝜷₀" => (y^(24:ℤ))
local notation "𝑩" => (y^(100:ℤ))
local notation "𝒘₁" => (x^800*y^(-3000:ℤ))
local notation "𝑫" => (y^(-10000:ℤ)/x^400)
local notation "𝑮" => (y^(200:ℤ))
local notation "𝑲" => (y^(10:ℤ))
local notation "𝑰" => Fin 9
local notation "𝑭" => Mirror.fee 𝑰 𝒓
local notation "𝒕₁" => (y^(-300000:ℤ))
local notation "𝛅" => (x^1601+x^4000/𝒕^2)
local notation "𝒇" => (64/(𝒖*L))
local notation "𝒉" => (y^(-50000000000:ℤ))
local notation "𝒃₀" => (𝒘*y^(10:ℤ))
variable {a : ℝ}
local notation "𝛈" => (y^(-50000000:ℤ))
local notation "𝑰₁" => Contour.phaseI
local notation "𝑳" => (Mica.leading 𝛈/𝒘)
local notation "𝒀" => (𝒓^3*(Mica.price a 𝒘 𝛈*𝒘))
local notation "𝑯" => (2*𝛂)
local notation "𝑾" => (2*(𝒃*𝒘))
local notation "𝑷" => ((3*𝒆)^2)
local notation "𝑭₂" => Furrow.direct L N 𝒛 𝒓 𝑷 𝑳
local notation "𝑵" => Vane.normLow 𝑯 𝒘
local notation "𝑴" => Vane.normHigh 8 𝑯 𝒘 𝑾
local notation "𝚻" => Quill.tails a 𝒓 𝒉 𝒏 (Quill.directCost 𝒛)
    (Quill.returnCost 𝒛 𝒓) (𝑭/2)
local notation "𝒆₁" => Quill.extra a 𝒓 𝒉 (Quill.returnCost 𝒛 𝒓)
local notation "𝒇₁" => ((102*𝒇*L)^2)
local notation "𝑲₀" => (𝑰₁/2+buffer a/y^2)
local notation "𝒦" => (𝑲₀/𝒘)
variable [NeZero L] {ψ : Wave (Site L)} {s : Base L x y}
local notation "𝑽₀" => ((1+10*𝒆)/2*𝑽)
local notation "𝑪" => Truncated.cost a ψ
variable {K M₁ P₀ : ℝ}
local notation "𝑭₀" => (√(K*𝑽₀+𝒆/𝒘*𝑽 + 𝒓^2*M₁)*√𝑪)
local notation "𝜀" => (32*𝒆+y^(-4:ℤ))

variable {n : ℕ}
local notation "𝔘" => primary s θ p n
local notation "𝔙" => rear s θ p n
local notation "𝑼" => Stem.input 𝒓 𝔘 ψ
local notation "𝔜" => total s θ p n ψ
local notation "𝔏" => loss s θ p n ψ
local notation "𝔓₀" => (profile L x y)
local notation "𝓟" => Axial.clip (pieces L 𝒗) θ 𝒕

local notation "𝑻" => Flux.incoming 𝒓 𝔙 ψ
local notation "𝑺" => Facet.tips L x
local notation "𝑯₁" => Aegis.main 𝑰 𝒓 𝑺
local notation "𝑯₂" => Aegis.main 𝑰 𝒓 (∅ : Finset (Site L))
local notation "𝒍" => (y^(1000000000000:ℤ))
local notation "𝒎₁" => (x^12)
local notation "𝑾₁" => trim 𝒇 𝒍 𝒎₁ 𝑯₁ 𝑯₂ 𝑻
local notation "𝒗₁" => (𝑽/𝒏)
local notation "𝝐" => (y^(-1000000000000:ℤ))
set_option maxHeartbeats 1600000


variable {C : ℝ}
local notation "𝑫₀" => (Quill.returnCost 𝒛 𝒓+Tansy.major 𝒛 C)
local notation "𝑫₁" => (Tansy.minor 𝒛 C)
local notation "𝚺" => Quill.tails a 𝒓 𝒉 𝒏 (Quill.directCost 𝒛) 𝑫₀ (𝑭/2)
local notation "𝓔" => Quill.extra a 𝒓 𝒉 𝑫₀


variable {φ : Momentum → ℝ}

variable {R : ℝ}
local notation "𝑫₂" => (2*(y*𝒘+𝑫₀))
local notation "𝓜" => (y*(𝒘/𝒏))
local notation "𝓡" => (64*(𝒇₁*(x^1601*𝑽)))
local notation "𝒰" => (2*𝓡)
local notation "𝒱" => (1/𝒏*𝓡+(2+2*(𝑭/2)^2)/𝒏*𝓡)
local notation "𝒳" => (20000*R*𝒗₁+(𝒗₁+𝒗₁))
local notation "𝒴" => (40000*R*𝒗₁/𝒍^2+(𝒱+𝝐*𝒗₁))
local notation "𝓩" => (4*𝑽/𝒍^2)
set_option maxHeartbeats 4200000

variable {δ p₀ ξ : ℝ} {β : Transfer.Point → ℝ}
local notation "𝔇" => (Oat.correction s θ p n ψ C R δ β)
local notation "𝓙" => (Hemp.send 𝒓 (0:𝑰) 𝑺 𝔇)
local notation "𝓟₁" => (Floret.main C φ 𝑾₁ 𝒓 𝒛 (pieces L 𝒗) (pieces L (𝒔/16)) 𝒁 𝔙 ψ)
local notation "𝚾" => (Ginkgo.send (fun _ _ => 1) 𝔇)
local notation "𝔓" => (PairLog.weighted a 𝛔 (𝓙+𝓟₁) + 𝒓*Ginkgo.weightedSum a 𝛔 𝚾)
local notation "𝑺₀" => Ribbon.Scale x L (p₀^6) (1/p₀) 𝒘
local notation "𝑷₁" => Clove.price 𝒛 a 𝛈 ξ 𝒓
local notation "𝑴₁" => ((Mallow.limit φ β+ξ)*(𝒘/𝒏*𝑽))
set_option maxHeartbeats 7200000

local notation "𝔅" => (Hawthorn.cost C R δ 1)
local notation "𝓒" => (Marigold.cost C p₀ δ)
local notation "𝓕" => (√(K*𝑽₀+𝒆/𝒘*𝑽 + 𝒓^2*𝑴₁)*√𝑪)

variable {b₁₅ A₁₅ G₁₅ J₁₅ : ℝ} {D₁₅ : Site L → Wave (Site L)}
local notation "𝓥₁" => Bramble.bare 𝒛 (pieces L 𝒗) (pieces L (𝒔/16)) 𝒁 𝑻
local notation "𝓥₂" => Seaweed.added 𝒛 (pieces L 𝒗) C φ 𝑾₁
local notation "𝓕₁" => (√(Seaweed.mark 𝒓 b₁₅ A₁₅ G₁₅ (𝒃*𝒘) J₁₅ (𝒆/𝒘*𝑽)
    (K*𝑽₀+𝒆/𝒘*𝑽 + 𝒓^2*𝑴₁))*√(Nettle.expense b₁₅ ψ D₁₅))

theorem result (c : Choice s θ p) (hL : 4 ∣ L) (h : Dill.Tame C β)
    (hm : 𝑺₀) (hs : spans y C) (hr : spans y R) (hR : 64*C ≤ R)
    (hn : n ≤ 𝑱) (pg : Thicket.Grid θ (3*𝛂) n) (pw : Plateau.Window 𝒔 p 𝒆 𝒁)
    (hφ : Offset.Tame C φ) (hd : spans y δ)
    (hp : 0 < p₀) (hp' : p₀ ≤ 1) (hp₁ : p₀^6 ≤ 1/(2*C)) (hp₂ : 16*R ≤ 1/p₀)
    (ha : 0 ≤ a) (hy : ample a y) (hl : -log x ≤ y^2) (ho : log (1/𝒘) ≤ y^2/2+1)
    (hb : 2*𝔅 ≤ y) (hh : 2*𝓒 ≤ y)
    (hk₀ : 0 ≤ K) (h₁ : 𝒓*((1+a*(𝒃*𝒘)^2)*𝑳) ≤ K)
    (h₂ : 𝒓^2*𝑷₁ ≤ K*𝒏)
    (q : Particles s N) (hψ : State .hard N ψ) (he : Moat.kinetic ψ ≤ x^4000*𝑽)
    (hb₁₅ : 0 < b₁₅) (h₁₅ : Seaweed.fit 𝒓 𝛔 𝑺 D₁₅ 𝓥₁ A₁₅ G₁₅)
    (h₂₅ : Seaweed.excess 𝒓 𝛔 (𝓙+𝓥₂) 𝚾 ≤ J₁₅)
    (hv : Floret.priced s θ p n ψ C R δ a ξ φ β) :
    𝑹/2 ≤ 𝓕₁+𝜀*𝑹 := by
  obtain ⟨A,T,hA,hT,ht,ht'⟩ := Pansy.result (n:=n) c hL hl h hm hs hd hr hR pw q hψ
  obtain ⟨G,Q,hG,hQ,hq,hq'⟩ :=
    Marigold.result (n:=n) c hL hl h hm hs hd hr hR hp hp' hp₁ hp₂ ho hψ
  obtain ⟨h₅,h₆⟩ := Gorse.enlarge s hb hh
  obtain ⟨hc,hg,h₃⟩ := hv
  have h₄ := Gorse.occupation (n:=n) ha hy hs hr c pw hl q hψ he ht ht' hq hq'
  exact Seaweed.finite (P₀:=𝑷₁) (M₁:=𝑴₁) (δ:=δ) (R:=R) (β:=β) c hn pg pw hφ hs ha hy hl
    hk₀ h₁ h₂ h₃ q hψ he hc (Gorse.support c hL h hm hs hr hR) hg
    (hA.mono h₅) (hG.mono h₆) hT hQ hb₁₅ h₁₅ h₂₅ h₄

end Seaweed
end Moat
