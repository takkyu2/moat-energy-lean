module

public import Moat.BasilResult

/-! # The joint physical approximation in narrow cells
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Basil
open Moat.Ruler Moat.Laurel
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
local notation "𝑵" => Vane.normLow 𝑯 𝒘
local notation "𝑴" => Vane.normHigh 8 𝑯 𝒘 𝑾
local notation "𝚻" => Quill.tails a 𝒓 𝒉 𝒏 (Hazel.cost 𝒛)
    (Quill.returnCost 𝒛 𝒓) (𝑭/2)
local notation "𝒆₁" => Quill.extra a 𝒓 𝒉 (Quill.returnCost 𝒛 𝒓)
local notation "𝒇₁" => ((102*𝒇*L)^2)
local notation "𝑲₀" => (𝑰₁/2+buffer a/y^2)
local notation "𝒦" => (𝑲₀/𝒘)
variable [NeZero L] {ψ : Wave (Site L)} {s : Base L x y}
local notation "𝑽₀" => ((1+10*𝒆)/2*𝑽)
local notation "𝑪" => Truncated.cost a ψ
local notation "𝑭₀" => (√(𝒦*𝑽₀+𝒆/𝒘*𝑽)*√𝑪)
local notation "𝜀" => (32*𝒆+y^(-4:ℤ))

local notation "𝓜" => (coefficient*(𝒆/𝒘*𝑽))
variable {n : ℕ}
local notation "𝔘" => primary s θ p n
local notation "𝔙" => rear s θ p n
local notation "𝑼" => Stem.input 𝒓 𝔘 ψ
local notation "𝔜" => total s θ p n ψ
local notation "𝔏" => loss s θ p n ψ
local notation "𝔓" => (profile L x y)
local notation "𝓟" => Axial.clip (pieces L 𝒗) θ 𝒕
variable {D : ℝ}
local notation "𝒢" => ((2+11*𝒆)*𝑽 - 4*𝔜)
local notation "𝖊" => error a D y

local notation "𝑺" => Laurel.seed s θ p n
local notation "𝑷" => Receiver.port 𝒓 (0:Fin 9) 𝓟
local notation "𝑸" => Receiver.port 𝒓 (1:Fin 9) 𝓟
local notation "𝑹₀" => Mirror.record 𝑰 𝒓 ψ
local notation "𝒗₀" => (fun u => 𝑺 u 𝑹₀)
local notation "𝒜" => (10*(𝒏*(8*𝖊*𝑽/𝑰₁)))
set_option maxHeartbeats 2000000
variable {τ δ : ℝ} {W : Finset (Site L)}
local notation "𝛘" => Jade.mask L 𝒘 τ
local notation "𝓦" => Wave (Mirror.Space 𝑰 (Site L))
local notation "𝒬" => totals 𝒓 𝒏 (0:Fin 9) 𝓟 s.density.pos 𝑺 𝔘 𝔙 ψ (τ^3*𝑹)
local notation "𝒖₀" => Laurel.lead s θ p n ψ
local notation "𝒰" => Avens.read 𝑸 s.density.pos
local notation "𝒱" => Mirror.Space 𝑰 (Site L)
local notation "𝑿" => (pieces L 𝒗)

local notation "𝒈" => Iris.field (s:=s) (θ:=θ) (p:=p) (n:=n) (ψ:=ψ) (τ:=τ)
local notation "𝔍" => Onyx.line 𝒓 𝒏 𝔙 ψ
local notation "𝔎" => Onyx.Estimate (s:=s) (θ:=θ) (p:=p) (n:=n) (ψ:=ψ) (τ:=τ)

def cells (s : Base L x y) (θ p : ℝ) (n : ℕ) (W : Finset (Site L))
    (o : Bool) (v : 𝓦) (u m : Site L) :=
  Avens.form W (pieces L (p+16*𝒔)) (Avens.read
    (Receiver.port 𝒓 (1:Fin 9) (Axial.clip (pieces L (p+16*𝒔)) θ 𝒕)) s.density.pos o
    (fun z => Laurel.seed s θ p n z v)) u m

def rest (s : Base L x y) (θ p : ℝ) (o : Bool) (u : Site L) :=
  Avens.residual (Receiver.port 𝒓 (0:Fin 9)
    (Axial.clip (pieces L (p+16*𝒔)) θ 𝒕) u) s.density.pos o

theorem both (c : Choice s θ p) (hn : n ≤ 𝑱)
    (pg : Thicket.Grid θ (3*𝛂) n) (pw : Plateau.Window 𝒔 p 𝒆 𝒁)
    (ha : 0 ≤ a) (hy : ample a y) (hl : -log x ≤ y^2) (ho : log (1/𝒘) ≤ y^2/2+1)
    (q : Particles s N) (hψ : State .hard N ψ) (he : kinetic ψ ≤ x^4000*𝑽) (hD : 0 < D)
    (hcost : 𝑪 ≤ 𝒏^2*𝒘/D*𝑽)
    (ht : 0 < τ) (ht' : τ ≤ 1/10^5) (ht₀ : 𝒆 ≤ τ^3) (hdef : 𝖊 ≤ τ^10)
    (hdef' : 80*𝖊 ≤ 𝑰₁*τ^3)
    (hw : Frame (δ*𝒘) W) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hi : 𝔎) (o : Bool) :
    (∑ k, ∑ m, ‖(√𝒏:ℂ) • fourier (fun u => cells s θ p n W o 𝑹₀ u m) k -
      (Axial.entry W m k:ℂ) • fourier (𝒈 o) k‖^2 ≤ cost*τ*𝑹) ∧
    (∑ u, ∑ m, ‖rest s θ p o u (cells s θ p n W o 𝑹₀ u m)‖^2 ≤ 10^35*(τ/δ)*𝑽) := by
  have hu : τ ≤ 1 := by linarith only [ht']
  exact ⟨result c hn pg pw ha hy hl ho q hψ he hD hcost ht hu ht₀ hdef' hw hδ' hi o,
    response c hn pg pw ha hy hl ho q hψ he hD hcost ht ht' ht₀ hdef hdef' hw hδ hδ' o⟩

end Basil
end Moat
