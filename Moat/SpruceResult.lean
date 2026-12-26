module

public import Moat.SpruceGuard

/-! # The physical contact response with quantitative charge and approximation costs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Spruce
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

local notation "𝒁₁" => pieces L 𝒗
local notation "𝓖" => Bramble.bare 𝒛 𝒁₁ (pieces L (𝒔/16)) 𝒁 𝑻
local notation "𝓥" => PairLog.coefficient 𝛔 𝓖
local notation "𝓩" => Skein.render (Skein.bulk (Skein.shiftV 𝓥))
local notation "𝙘" => (Contour.contactD*Contour.phaseI^2)
local notation "𝙃" => (𝒘/𝒏*𝑽)
set_option maxHeartbeats 3200000
local notation "𝓡" => (64*(𝒇₁*(x^1601*𝑽)))
local notation "𝒱" => (1/𝒏*𝓡+(2+2*(𝑭/2)^2)/𝒏*𝓡)
local notation "𝒰" => (4*(1/𝒏*(𝒇₁*(2*𝒏*𝑽))))
local notation "𝒫" => (4/𝒏)
local notation "𝓓" => (34*(4^8*Quill.returnCost 𝒛 𝒓))
local notation "𝑮₀" => (y^(200000000000:ℤ))
local notation "𝓚" => (x^3900*𝑽)
local notation "𝓠" => Bamboo.margin 𝑮₀ 𝓓 𝒗₁
local notation "𝓛" => Bamboo.loss L 𝒇 𝑮₀ 𝒔 𝓓 𝒗₁ 𝒱 𝒰 𝒫 𝓚
variable {K₀ : Finset (Site L)}
local notation "𝓜" => Wren.weights 𝒁₁ (pieces L (𝒔/16)) 𝒁 𝒛
local notation "𝔪" => (fun k p : Site L => -(Vane.escape (Cloud.part L 𝒖) 8 (32*θ) (2*𝛔) k *
    Vane.escape (Cloud.part L 𝒖) 8 (32*θ) (2*𝛔) p))
local notation "𝓕" => Flux.matrix 𝛔 𝔪 𝓜
local notation "𝓨" => Wave (Mirror.Space 𝑰 (Site L))
local notation "𝓤" => Nettle.response 𝑺 (Skein.combined 𝑯₁ 0 𝓥)
set_option maxHeartbeats 4200000
def price (r e ξ : ℝ) := r^3*(𝙘/16+ξ) + e

theorem result (c : Choice s θ p) (pw : Plateau.Window 𝒔 p 𝒆 𝒁)
    (hx : Drift.Small x) (hl : -log x ≤ y^2) (hy₀ : ample a y) (hτ : 0 < τ)
    (hq : 0 < q) (hq' : q ≤ 1/2) (hy : spans y q) (he : 0 < ε) (he' : ε ≤ 1)
    (hξ : ∀ b, 0 ≤ b → b ≤ x → Bramble.rate τ q ε x b ≤ 𝙘/16+ξ)
    (qN : Particles s N) (hψ : State .hard N ψ) (hh : 𝓐)
    (hE : kinetic ψ ≤ x^4000*𝑽) (hk : (K₀.card:ℝ) ≤ 𝓚) :
    ∃ Z : Site L → 𝓨, (∀ x ∈ K₀, Z x = 0) ∧
      ∑ x, ‖lower (𝑯₂ x) (Z x)‖^2 ≤ price 𝒓 𝒆 ξ * 𝙃 ∧
      ∑ x, ‖𝓤 x-Z x‖^2 ≤ 𝒆*𝙃 := by
  obtain ⟨Z,hz,h₁,h₂⟩ := guard (n:=n) c pw hl hy₀ qN hψ hE hk
  have ht := Bramble.actual c pw hx hl hτ hq hq' hy he he' hξ qN hψ hh
  refine ⟨Z,hz,h₁.trans ?_,h₂⟩
  rw [price,add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left ht (pow_nonneg s.dilation.pos.le _)) le_rfl

end Spruce
end Moat
