module

public import Moat.LotusReplace
public import Moat.LotusError

/-! # Quantitative recombination of the measured cells on the physical grid
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Lotus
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

def lack (C δ τ : ℝ) :=
  2*price C δ*(Basil.cost*τ) + 2*area C*(400*C*δ)^2*(4*4000000^2)

def extent (C : ℝ) := area C * C^2 * (4*4000000^2)

set_option maxHeartbeats 4000000 in
theorem mismatch (c : Choice s θ p) (hn : n ≤ 𝑱)
    (pg : Thicket.Grid θ (3*𝛂) n) (pw : Plateau.Window 𝒔 p 𝒆 𝒁)
    (ha : 0 ≤ a) (hy : ample a y) (hl : -log x ≤ y^2) (ho : log (1/𝒘) ≤ y^2/2+1)
    (q : Particles s N) (hψ : State .hard N ψ) (he : kinetic ψ ≤ x^4000*𝑽) (hD : 0 < D)
    (hcost : Truncated.cost a ψ ≤ 𝒏^2*𝒘/D*𝑽)
    (ht : 0 < τ) (ht' : τ ≤ 1/10^5) (ht₀ : 𝒆 ≤ τ^3) (hdef : 𝖊 ≤ τ^10)
    (hdef' : 80*𝖊 ≤ 𝑰₁*τ^3)
    (hi : 𝔎) (hL : 4 ∣ L) (hs : 𝑺₁)
    (h : Dill.Tame C β) (hc : spans y C) (hd : spans y δ) (hd' : δ ≤ 1)
    (hτ : 37*τ+14*δ ≤ 1/(16*C)) :
    mass (𝔛-𝖎) ≤ lack C δ τ * 𝔅 ∧ mass 𝖎 ≤ extent C * 𝔅 := by
  have hδ := (s.fixed hd).pos
  have hw := Cumin.window s hd
  have h₁ := (Basil.both c hn pg pw ha hy hl ho q hψ he hD hcost ht ht' ht₀ hdef hdef' hw hδ hd' hi o).1
  obtain ⟨hf,hh⟩ := Cumin.sampled (o:=o) c hL h hs hc
  have hx := ((s.C 9).mul (s.fixed hc)).mul s.width
  have h₂ := error h.pos s.width.pos hδ hw (((s.C 2).mul hx).le (s.unit.div (s.C 2)))
    (s.unit.le (hx.mul s.box_bound)) hf hh (pulse 𝒏 𝒞) (standard 𝑾 (𝒈 o))
  have hv := volume_pos L
  have hv' := s.width.pos
  have hv₀ := s.total.pos
  have hi₁ : mass (𝔛-𝔜₀) ≤ price C δ*(Basil.cost*τ) * 𝔅 := by
    have := price_nonneg h.pos δ
    exact h₂.trans ((mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq (by ring))
  have ht₁ : τ ≤ 1 := by linarith only [ht']
  have ht₂ : 𝒆 ≤ τ^2 := ht₀.trans (pow_le_pow_of_le_one ht.le ht₁ (by decide))
  obtain ⟨_,_,hz,hm⟩ := Iris.result c hl q hψ he ht ht₁ ht₂ hi
  have hm' : (∑ K, ‖fourier (𝒈 o) K‖^2) ≤ 𝓐*𝑹 :=
    (single_le_sum (f:=fun j => ∑ K, ‖fourier (𝒈 j) K‖^2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ o)).trans hm
  have ht₃ := ((s.C 2).mul (((s.C 24).mul (s.fixed hc)).mul s.width)).le (s.unit.div (s.C 2))
  have hl' := s.unit.le ((((s.C 2).mul (s.fixed hc)).mul s.width).mul s.box_bound)
  have hA := area_pos h.pos
  refine ⟨?_,(ideal_bound h hv' ht₃ hl' (𝒈 o) o).trans
    ((mul_le_mul_of_nonneg_left hm' (by positivity)).trans_eq (by unfold extent;ring))⟩
  obtain ⟨_,h₃,h₄,h₅,_⟩ := Cumin.margins c hc
  have hu := Vane.inside (L:=L) s.shift.pos (s.shift.le (s.unit.div (s.C 20)))
  have hd₁ := Cumin.precision s hc hd
  have hi₂ := replace h hv' ht₃ hl' hd' hw hf
    (Cumin.point hL hs h h₅ h₃ h₄ (hz o)
      (((s.C 14).mul ((s.fixed hd).mul s.width)).le (c.tilt.div (s.C 2)))
      (show 37*τ*𝒘+14*(δ*𝒘) ≤ 𝒘/(16*C) by
        rw [←mul_assoc 14,←add_mul]
        exact (mul_le_mul_of_nonneg_right hτ hv'.le).trans_eq (by ring)) hw
      (Tray.part_pos s.shift.pos (s.shift.le s.unit)) hu hd₁.1)
  have hi₃ : mass (𝔜₀-𝖎) ≤ area C*(400*C*δ)^2*𝓐*𝔅 :=
    hi₂.trans ((mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hd₁.2.1 hd₁.2.2 2) (by positivity))
      hm' (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq (by ring))
  exact (compare hi₁ hi₃).trans_eq (by unfold lack;ring)

end Lotus
end Moat
