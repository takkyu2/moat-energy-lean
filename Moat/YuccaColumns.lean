module

public import Moat.LotusResult

/-! # Unweighted mass of both axes of the physical quartic correction
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Yucca
open Moat.Lotus
open Moat.Ruler
open Moat.Quill Moat.Aster Moat.Chords Moat.Spectral Moat.Cloud Moat.Pane Moat.Aperture
open Moat.Receiver Moat.Escort Moat.Mirror
variable {L N : ℕ} [NeZero L] {x y : ℝ}
variable {s : Base L x y} {θ p : ℝ} {n : ℕ}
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
local notation "𝑰" => Fin 9
local notation "𝑭" => Mirror.fee 𝑰 𝒓
local notation "𝒕₁" => (y^(-300000:ℤ))
local notation "𝛅" => (x^1601+x^4000/𝒕^2)
local notation "𝒇" => (64/(𝒖*L))
local notation "𝒉" => (y^(-50000000000:ℤ))
local notation "𝒃₀" => (𝒘*y^(10:ℤ))

local notation "𝒗₁" => pieces L 𝒗
local notation "𝑪" => Axial.clip 𝒗₁ θ 𝒕
local notation "𝒮" => edges L (16*(x^404)^2) (x^1198)
local notation "𝑲" => Site L
local notation "𝑯" => Aegis.main 𝑰 𝒓 𝒮
local notation "𝑩₀" => (𝒃*𝒘)
local notation "𝑬" => (𝒆*𝑹)
local notation "𝜈₀" => (y^(-40:ℤ))
variable {ψ : Wave (Site L)} {W : Finset (Site L)} {b d t a D τ δ : ℝ}
    {o : Bool} {z : Site L}
local notation "𝑻" => Aster.take 𝒮 𝒗₁ b θ o z
local notation "𝑰₀" => Aster.error 𝒮 𝒗₁ b θ 𝒕 o z
set_option maxHeartbeats 1200000

local notation "𝑹₀" => Mirror.record 𝑰 𝒓 ψ
local notation "𝒞" => Basil.cells s θ p n (pieces L (δ*𝒘)) o 𝑹₀
local notation "𝒟" => (∑ u, ∑ m, ‖Basil.rest s θ p o u (𝒞 u m)‖^2)
local notation "𝑰₁" => Contour.phaseI
local notation "𝖊" => Laurel.error a D y
local notation "𝒈" => Iris.field (s:=s) (θ:=θ) (p:=p) (n:=n) (ψ:=ψ) (τ:=τ)
local notation "𝔎" => Onyx.Estimate (s:=s) (θ:=θ) (p:=p) (n:=n) (ψ:=ψ) (τ:=τ)
local notation "𝑮₁" => (y^(1000000000000:ℤ))
local notation "𝑾" => pieces L (δ*𝒘)
local notation "𝔘" => Sedge.column s θ p n 𝑾 o ψ 𝒇 𝑮₁
local notation "𝔚" => Sedge.wave s θ p n 𝑾 o ψ 𝒇 𝑮₁ 𝑻
local notation "𝔜" => (fun k m => (Axial.entry W m k:ℂ) • fourier (𝒈 o) k)
local notation "𝛤" => (gain b o z)
set_option maxHeartbeats 2300000

variable {R : ℝ}
local notation "𝑱₀" => Axial.Label L
local notation "𝓑" => (R*𝒘)

local notation "𝓣" => (fun j => Sedge.wave s θ p n 𝑾 o ψ 𝒇 𝑮₁
  (Aster.take 𝒮 𝒗₁ (R*𝒘) θ o j))
local notation "𝓖" => Dahlia.zone L (R*𝒘) θ o


open Moat.Shear
variable {C α B : ℝ} {β : Transfer.Point → ℝ}
local notation "𝒳" => Cloud.part L 𝒖
local notation "𝜇" => Fennel.kernel L 𝒘
local notation "𝜹" => (2*((12:ℕ):ℝ)*𝒖)
local notation "𝜀" => (C*(12*(4*𝜹+28*(δ*𝒘))/𝒘))
local notation "𝖋" => (fun m => Dill.blend 𝒳 12 (Dill.raw C 𝒘 θ β o m))
local notation "𝓡" => (Fennel.signal 𝒓 (0:𝑰) 𝒮 𝒗₁ 𝓑 θ o 𝔘)
local notation "𝓕" => (Dahlia.model 𝓑 𝑩₀ o 𝑾 (𝒈 o))
local notation "𝓞" => (Fennel.output 𝒏 𝜇 𝑾 𝖋 (Aster.window 𝒗₁ 𝓑 θ o) 𝔘)
local notation "𝓠" => (Ginkgo.transport 𝒓 (0:𝑰) (Rowan.low 𝒮) 𝓞)
local notation "𝖆" => ((4*𝒏:ℝ):ℂ)
local notation "𝖒" => Fennel.model 𝑾 𝖋 (𝒈 o)
local notation "𝖎" => ideal 𝒘 β o (𝒈 o)
local notation "𝖚" => (Fennel.quota (9*C) (Fennel.overhead C δ (Fennel.penalty C R)))

local notation "𝒅₁" => (1/(2*C))
local notation "𝑺₁" => (Ribbon.Scale x L α B 𝒘)

local notation "𝖉" => (Dahlia.constant R*(τ/δ))
local notation "𝔄" => (𝒘*𝑽^2*𝑹)

variable {k u P : Site L}
local notation "𝑻₀" => (16*(R*𝒘))
local notation "𝔉" => (fun i => Cumin.correction s θ p n ψ i C R δ β)
local notation "𝔇" => (∑ i, Cumin.correction s θ p n ψ i C R δ β)

variable {p₀ : ℝ}
local notation "𝑺₂" => Ribbon.Scale x L (p₀^6) (1/p₀) 𝒘

local notation "𝔛" => (extract 𝑾 𝖋 (pulse 𝒏 𝒞))
local notation "𝔜₀" => (extract 𝑾 𝖋 (standard 𝑾 (𝒈 o)))
local notation "𝔅" => (𝒘^3 * 𝑽^2 * 𝑹)
local notation "𝓐" => (4*4000000^2)
local notation "𝓒" => Oat.principal C o
local notation "𝕃" => Oat.limit C R p₀ a
local notation "𝓴" => ((8*𝒏)^2 * 𝒏 * (𝑽^2/2))

local notation "𝔈" => lack C δ τ
local notation "𝖂" => (𝒘^3 * 𝑽^2)
local notation "𝖃" => (Ginkgo.bill a 𝛔 𝑻₀ (𝔉 o))

local notation "𝔖" => score L C 𝒘 β
local notation "𝔐" => (∑ K, ‖fourier (𝒈 o) K‖^2)
local notation "𝔐₀" => (∑ i, ∑ K, ‖fourier (𝒈 i) K‖^2)
local notation "𝔘₀" => Oat.correction s θ p n ψ C R δ β
local notation "𝚾" => Ginkgo.weightedSum a 𝛔 (Ginkgo.send (fun _ _ => 1) 𝔘₀)

local notation "𝓥" => (𝑽^2*(𝒘/𝒏*𝑽))
local notation "𝓠₁" => ((8*𝒏)^2*𝒏)
set_option maxHeartbeats 5300000

def size (C δ τ : ℝ) := (lack C δ τ+extent C)/8

theorem one (c : Choice s θ p) (hn : n ≤ 𝑱)
    (pg : Thicket.Grid θ (3*𝛂) n) (pw : Plateau.Window 𝒔 p 𝒆 𝒁)
    (ha : 0 ≤ a) (hy : ample a y) (hl : -log x ≤ y^2) (ho : log (1/𝒘) ≤ y^2/2+1)
    (q : Particles s N) (hψ : State .hard N ψ) (he : kinetic ψ ≤ x^4000*𝑽) (hD : 0 < D)
    (hcost : Truncated.cost a ψ ≤ 𝒏^2*𝒘/D*𝑽)
    (ht : 0 < τ) (ht' : τ ≤ 1/10^5) (ht₀ : 𝒆 ≤ τ^3) (hdef : 𝖊 ≤ τ^10)
    (hdef' : 80*𝖊 ≤ 𝑰₁*τ^3)
    (hi : 𝔎) (hL : 4 ∣ L) (hs : 𝑺₂)
    (h : Dill.Tame C β) (hc : spans y C) (hd : spans y δ) (hd' : δ ≤ 1)
    (hτ : 37*τ+14*δ ≤ 1/(16*C)) :
    𝓠₁*Lotus.mass (𝔉 o) ≤ 2*(lack C δ τ+extent C)*𝔅 := by
  have ha₀ : 𝓠₁*Lotus.mass (𝔉 o) ≤ Lotus.mass 𝔛 := by
    simp only [Lotus.mass,Lotus.cost,one_mul,mul_sum]
    refine sum_le_sum fun k _ => sum_le_sum fun u _ => ?_
    rw [←mul_sum]
    exact Lotus.active c k u
  obtain ⟨h₁,h₂⟩ := Lotus.mismatch (o:=o) c hn pg pw ha hy hl ho q hψ he hD hcost ht ht' ht₀ hdef hdef' hi hL hs h hc hd hd' hτ
  have hx := Lotus.add (𝔛-𝖎) 𝖎
  rw [sub_add_cancel] at hx
  linarith only [ha₀,hx,h₁,h₂]

theorem scale (s : Base L x y) (m A : ℝ)
    (h : 𝓠₁*m ≤ 8*A*𝔅) : m ≤ (A/8/y^2)*𝓥 := by
  have hn := s.density.pos
  have hv := volume_pos L
  have hy := s.pos
  apply le_of_mul_le_mul_left _ (show 0 < 𝓠₁ by positivity)
  refine h.trans_eq ?_
  have he : 𝒘^2*y^2 = 𝒏 := by
    rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero 2 hy.ne'),←pow_mul]
  generalize 𝒘 = w at he ⊢
  generalize 𝒏 = n at he hn ⊢
  field_simp
  rw [←he]
  ring

theorem columns (c : Choice s θ p) (hn : n ≤ 𝑱)
    (pg : Thicket.Grid θ (3*𝛂) n) (pw : Plateau.Window 𝒔 p 𝒆 𝒁)
    (ha : 0 ≤ a) (hy : ample a y) (hl : -log x ≤ y^2) (ho : log (1/𝒘) ≤ y^2/2+1)
    (q : Particles s N) (hψ : State .hard N ψ) (he : kinetic ψ ≤ x^4000*𝑽) (hD : 0 < D)
    (hcost : Truncated.cost a ψ ≤ 𝒏^2*𝒘/D*𝑽)
    (ht : 0 < τ) (ht' : τ ≤ 1/10^5) (ht₀ : 𝒆 ≤ τ^3) (hdef : 𝖊 ≤ τ^10)
    (hdef' : 80*𝖊 ≤ 𝑰₁*τ^3)
    (hi : 𝔎) (hL : 4 ∣ L) (hs : 𝑺₂)
    (h : Dill.Tame C β) (hc : spans y C) (hd : spans y δ) (hd' : δ ≤ 1)
    (hτ : 37*τ+14*δ ≤ 1/(16*C)) :
    Lotus.mass 𝔘₀ ≤ (size C δ τ/y^2)*𝓥 := by
  have hm : Lotus.mass 𝔘₀ ≤ 2*Lotus.mass (𝔉 true)+2*Lotus.mass (𝔉 false) := by
    rw [Oat.correction,Fintype.sum_bool]
    exact Lotus.add _ _
  unfold size
  apply scale s
  have hh := mul_le_mul_of_nonneg_left hm (mul_nonneg (sq_nonneg (8*𝒏)) s.density.pos.le)
  have h₁ := one (R:=R) (o:=true) c hn pg pw ha hy hl ho q hψ he hD hcost ht ht' ht₀ hdef hdef' hi hL hs h hc hd hd' hτ
  have h₂ := one (R:=R) (o:=false) c hn pg pw ha hy hl ho q hψ he hD hcost ht ht' ht₀ hdef hdef' hi hL hs h hc hd hd' hτ
  linarith only [hh,h₁,h₂]

end Yucca
end Moat
