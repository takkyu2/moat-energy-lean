module

public import Moat.SpruceResult
public import Moat.SeaweedResult
public import Moat.YuccaResult

/-! # The sharp trace approximation on the same near-minimizing states
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Fig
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

variable {q ξ τ ε d t R δ : ℝ} {β : Transfer.Point → ℝ}
local notation "𝓒" => Clove.price 𝒛 a 𝛈 ξ 𝒓
local notation "𝓐" => Wren.accurate (s:=s) (θ:=θ) (p:=p) (n:=n) (ψ:=ψ)
  (τ:=t) (C:=1/q^6) (ε:=ε)
local notation "𝑷₀" => (Lilac.price a ξ y/𝒘)
local notation "𝓑" => ((Mallow.limit φ β + ξ)*(𝒘/𝒏*𝑽))
local notation "𝒁₁" => pieces L 𝒗
local notation "𝒈₁" => Iris.field (s:=s) (θ:=θ) (p:=p) (n:=n) (ψ:=ψ) (τ:=t)
local notation "𝓞" => Onyx.Estimate (s:=s) (θ:=θ) (p:=p) (n:=n) (ψ:=ψ) (τ:=t)
local notation "𝓣" => Tansy.discrepancy 𝒏 (Cloud.part L 𝒖) 𝒁₁ 8 𝑾₁ 𝒈₁
local notation "𝛽" => (𝒘/(32*C))
local notation "𝜹" => (2*((8:ℕ):ℝ)*𝒖)
local notation "𝜂" => (C*(𝒘⁻¹*(12*(2*𝜹))))

open Moat.Truncated
variable {u : Repulsion} {K' : ℝ}
local notation "𝒶" => comparison u
local notation "𝓟₀" => parameter u
local notation "𝖊" => Laurel.error 𝒶 (Jade.ceiling K' y) y
local notation "𝔗" => Oat.correction s θ p n ψ C R δ β
local notation "𝓙" => (Hemp.send 𝒓 (0:𝑰) 𝑺 𝔗)
local notation "𝕄" => (Floret.main C φ 𝑾₁ 𝒓 𝒛 𝒁₁ (pieces L (𝒔/16)) 𝒁 𝔙 ψ)
local notation "𝚾" => Ginkgo.weightedSum a 𝛔 (Ginkgo.send (fun _ _ => 1) 𝔗)
local notation "𝔓" => (PairLog.weighted a 𝛔 (𝓙+𝕄) + 𝒓*𝚾)
local notation "𝕯" => Mallow.fee φ β C R τ q d ε x (y^(-10:ℤ)*log (1/𝒘)) a 𝒘 ε 𝜂 δ t 𝒶 y 𝒓
set_option maxHeartbeats 5000000

local notation "𝓥₂" => Seaweed.added 𝒛 𝒁₁ C φ 𝑾₁
local notation "𝓦₁" => Ginkgo.send (fun _ _ => 1) 𝔗
local notation "𝔈₁" => Seaweed.excess 𝒓 𝛔 (𝓙+𝓥₂) 𝓦₁
local notation "𝔋" => (𝒘/𝒏*𝑽)
set_option maxHeartbeats 6200000

variable {D₀ : Site L → Wave (Site L)} {K₀ : Finset (Site L)}
local notation "𝓥₁" => Bramble.bare 𝒛 𝒁₁ (pieces L (𝒔/16)) 𝒁 𝑻
local notation "𝙘" => (Contour.contactD*Contour.phaseI^2)
local notation "𝓚" => (x^3900*𝑽)
local notation "𝔄₀" => (Spruce.price 𝒓 𝒆 ξ * 𝔋)

def fits (s : Base L x y) (θ p : ℝ) (n : ℕ) (ψ : Wave (Site L)) (D : Site L → Wave (Site L))
    (ξ : ℝ) : Prop :=
  Seaweed.fit 𝒓 𝛔 𝑺 D
    (Bramble.bare (sizes L x y θ p) (pieces L (p+16*𝒔)) (pieces L (𝒔/16)) 𝒁
      (Flux.incoming 𝒓 (rear s θ p n) ψ))
    (Spruce.price 𝒓 𝒆 ξ * 𝔋) (𝒆*𝔋)

theorem trace (c : Choice s θ p) (pw : Plateau.Window 𝒔 p 𝒆 𝒁)
    (hx : Drift.Small x) (hl : -log x ≤ y^2)
    (hτ : 0 < τ) (hq : 0 < q) (hq' : q ≤ 1/2) (hy : spans y q)
    (he : 0 < ε) (he' : ε ≤ 1)
    (hξ : ∀ b, 0 ≤ b → b ≤ x → Bramble.rate τ q ε x b ≤ 𝙘/16+ξ)
    (qN : Particles s N) (hψ : State .hard N ψ)
    (hc : 𝑰₁/2 ≤ Jade.ceiling K' y) (hu' : 1+9*𝓟₀ ≤ 𝑰₁/2*y)
    (hcost : Truncated.cost 𝓟₀ ψ ≤ Jade.bound K' x y*𝑽)
    (hy₀ : ample 𝒶 y)
    (ht₀ : 0 < t) (ht₁ : t ≤ 1/10^5) (ht₂ : 𝒆 ≤ t^3)
    (hq₁ : 1/q^6 ≤ y)
    (h₁ : 37*t ≤ ε) (h₂ : (Onyx.tolerance+10^15)*t ≤ ε)
    (h₃ : Wren.factor (1/q^6)*t^2 ≤ ε) (hO : 𝓞)
    (hk : (K₀.card:ℝ) ≤ 𝓚) (hD : Nettle.Localized K₀ D₀) :
    fits s θ p n ψ D₀ ξ := by
  have ht : 𝒆 ≤ t^2 := ht₂.trans
    (pow_le_pow_of_le_one ht₀.le (by linarith only [ht₁]) (by decide))
  have hh := Wren.accurate_of c hl pw hy₀ qN hψ hc hu' hcost ht₀ ht₁ ht hO
    (by positivity : 0 < 1/q^6) hq₁ h₁ h₂ h₃
  have hE := (Jade.protect s hc hu' hcost).1
  exact ⟨K₀,hD,Spruce.result c pw hx hl hy₀ hτ hq hq' hy he he' hξ qN hψ hh hE hk⟩

end Fig
end Moat
