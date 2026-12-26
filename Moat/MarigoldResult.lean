module

public import Moat.MarigoldAxis
public import Moat.MarigoldAppend

/-! # Actual four-body correction with its symbol and local occupation estimates
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Marigold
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
local notation "𝒞" => Basil.cells s θ p n W o 𝑹₀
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
local notation "𝖎" => Cumin.ideal 𝒘 β o (𝒈 o)
local notation "𝖚" => (Fennel.quota (9*C) (Fennel.overhead C δ (Fennel.penalty C R)))

local notation "𝒅₁" => (1/(2*C))
local notation "𝑺₁" => (Ribbon.Scale x L α B 𝒘)

local notation "𝖉" => (Dahlia.constant R*(τ/δ))
local notation "𝔄" => (𝒘*𝑽^2*𝑹)


local notation "𝔉" => (Cumin.correction s θ p n ψ o C R δ β)

variable {p₀ : ℝ}
local notation "𝑺₂" => Ribbon.Scale x L (p₀^6) (1/p₀) 𝒘
local notation "𝔅" => (cost C p₀ δ*(𝒘/𝒏))
local notation "𝓔" => Kelp.packet 𝒏 𝜇 𝑾 𝖋 (Aster.window 𝒗₁ 𝓑 θ o)
local notation "𝔗" => Kelp.table 𝛔 𝓔
local notation "𝓙" => (𝑲 × 𝑱₀)
local notation "𝑿" => (Wave (Space 𝑰 (Site L)))
local notation "𝔇" => (Oat.correction s θ p n ψ C R δ β)
local notation "𝚯" => (Ginkgo.send (fun _ _ => 1))
set_option maxHeartbeats 3400000

theorem oriented (c : Choice s θ p) (hL : 4 ∣ L) (hl : -log x ≤ y^2)
    (h : Dill.Tame C β) (hs : 𝑺₂) (hc : spans y C)
    (hd : spans y δ) (hr : spans y R) (hR : 64*C ≤ R)
    (hp : 0 < p₀) (hp' : p₀ ≤ 1) (hp₁ : p₀^6 ≤ 𝒅₁) (hp₂ : 16*R ≤ 1/p₀)
    (ho : log (1/𝒘) ≤ y^2/2+1) (hψ : State .hard N ψ) (o : Bool) :
    ∃ (A : Verbena.Symbol L 𝓙) (U : Verbena.Input L 𝓙 𝑿),
      Verbena.Wide 𝒇 𝔅 12 A ∧
      Verbena.build A U = Verbena.bulk (Ginkgo.coeff 𝛔
        (𝚯 (Cumin.correction s θ p n ψ o C R δ β))) ∧
      Skein.raw U ≤ 𝑽 ∧
      Skein.single 𝒇 𝑯 U + Skein.pair 𝒇 𝑯 U + Verbena.triple 𝒇 𝑯 U ≤ 2*𝑽/𝑮₁^2 := by
  exact ⟨_,_,axis (o:=o) c hL hl h hs hc hd hr hR hp hp' hp₁ hp₂ ho,
    build (s:=s) (n:=n) (ψ:=ψ) (p:=p),
    Sedge.column_bound (o:=o) (d:=𝒇) (n:=n) c hl (Cumin.window s hd) hψ
      (s.unit.le (s.power 1000000000000))⟩

theorem result (c : Choice s θ p) (hL : 4 ∣ L) (hl : -log x ≤ y^2)
    (h : Dill.Tame C β) (hs : 𝑺₂) (hc : spans y C)
    (hd : spans y δ) (hr : spans y R) (hR : 64*C ≤ R)
    (hp : 0 < p₀) (hp' : p₀ ≤ 1) (hp₁ : p₀^6 ≤ 𝒅₁) (hp₂ : 16*R ≤ 1/p₀)
    (ho : log (1/𝒘) ≤ y^2/2+1) (hψ : State .hard N ψ) :
    ∃ (A : Verbena.Symbol L (𝓙 ⊕ 𝓙)) (U : Verbena.Input L (𝓙 ⊕ 𝓙) 𝑿),
      Verbena.Wide 𝒇 (2*𝔅) 12 A ∧
      Verbena.build A U = Verbena.bulk (Ginkgo.coeff 𝛔 (𝚯 𝔇)) ∧
      Skein.raw U ≤ 2*𝑽 ∧
      Skein.single 𝒇 𝑯 U + Skein.pair 𝒇 𝑯 U + Verbena.triple 𝒇 𝑯 U ≤ 4*𝑽/𝑮₁^2 := by
  obtain ⟨A,U,hA,hU,h₁,h₂⟩ := oriented (n:=n) c hL hl h hs hc hd hr hR hp hp' hp₁ hp₂ ho hψ true
  obtain ⟨D,V,hD,hV,h₃,h₄⟩ := oriented (n:=n) c hL hl h hs hc hd hr hR hp hp' hp₁ hp₂ ho hψ false
  refine ⟨Azalea.append A D,Azalea.append U V,hA.append hD,?_,?_,?_⟩
  · rw [build_append,hU,hV,add_bulk,Oat.correction,Fintype.sum_bool]
  · rw [Azalea.raw_append]
    linarith only [h₁,h₃]
  rw [Azalea.single_append,Azalea.pair_append,triple_append,add_add_add_comm
    (Skein.single 𝒇 𝑯 U),add_add_add_comm]
  exact (add_le_add h₂ h₄).trans_eq (by ring)

end Marigold
end Moat
