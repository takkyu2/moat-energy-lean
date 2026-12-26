module

public import Moat.AsterRates
public import Moat.AsterParse

/-! # The moved leg recovers the physical trimer signal on a growing family of shifts
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Aster
open Moat.Ruler
open Moat.Quill Moat.Chords Moat.Spectral Moat.Cloud Moat.Pane Moat.Aperture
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
local notation "𝑻" => take 𝒮 𝒗₁ b θ o z
local notation "𝑰₀" => error 𝒮 𝒗₁ b θ 𝒕 o z
set_option maxHeartbeats 1200000

local notation "𝑹₀" => Mirror.record 𝑰 𝒓 ψ
local notation "𝒞" => Basil.cells s θ p n W o 𝑹₀
local notation "𝒟" => (∑ u, ∑ m, ‖Basil.rest s θ p o u (𝒞 u m)‖^2)
local notation "𝑰₁" => Contour.phaseI
local notation "𝖊" => Laurel.error a D y
local notation "𝒈" => Iris.field (s:=s) (θ:=θ) (p:=p) (n:=n) (ψ:=ψ) (τ:=τ)
local notation "𝔎" => Onyx.Estimate (s:=s) (θ:=θ) (p:=p) (n:=n) (ψ:=ψ) (τ:=τ)
local notation "𝑮₁" => (y^(1000000000000:ℤ))
local notation "𝔘" => Sedge.column s θ p n W o ψ 𝒇 𝑮₁
local notation "𝔚" => Sedge.wave s θ p n W o ψ 𝒇 𝑮₁ 𝑻
local notation "𝔜" => (fun k m => (Axial.entry W m k:ℂ) • fourier (𝒈 o) k)
local notation "𝛤" => (gain b o z)
set_option maxHeartbeats 2300000

def amount : ℝ := 10^37 + 2*Basil.cost

theorem amount_pos : 0 < amount := by unfold amount; have := Basil.cost_pos; positivity

theorem uniform (c : Choice s θ p) (pw : Plateau.Window 𝒔 p 𝒆 𝒁)
    (hl : -log x ≤ y^2) (hw : Frame (δ*𝒘) W) (q : Particles s N)
    (hψ : State .hard N ψ) :
    Skein.raw 𝔚 ≤ 5*𝑹 ∧
      Skein.single 𝒇 𝑯 𝔚 + Skein.pair 𝒇 𝑯 𝔚 + Verbena.triple 𝒇 𝑯 𝔚 ≤
        10*𝑹/𝑮₁^2 := by
  have hg : 1 ≤ 𝑮₁ := s.unit.le (s.power _)
  have H := Sedge.shield_price (n:=n) (o:=o) (d:=𝒇) c pw hl hw hψ hg 𝑻
  have hh := full_cost (b:=b) (o:=o) (z:=z) c q hψ
  exact ⟨H.1.trans hh,H.2.trans (div_le_div_of_nonneg_right
    (by linarith only [hh]) (sq_nonneg _))⟩

theorem price (c : Choice s θ p) (pw : Plateau.Window 𝒔 p 𝒆 𝒁)
    (hl : -log x ≤ y^2) (hw : Frame (δ*𝒘) W) (q : Particles s N)
    (hψ : State .hard N ψ) (he : kinetic ψ ≤ x^4000*𝑽)
    (hb : 𝒘 ≤ b) (hz : gap z 0 ≤ 𝑩₀) :
    (∑ u, ∑ m, ‖𝔚 u m - (𝛤:ℂ) • (√𝒏:ℂ) • 𝒞 u m‖^2) ≤ 6*𝑬 + 4*𝒏*𝒟 := by
  have hg := gain_unit b o z
  have hL : 1 ≤ 𝒇*L := s.unit.le (s.localization.mul s.box_bound)
  have hh := Sedge.result (n:=n) (o:=o) (t:=𝑮₁) c pw hl hw hψ q he s.localization.pos hL
    ((Screen.unit_sq hg.1 hg.2).trans hg.2) 𝑻
  have h₁ := cost (o:=o) c hb q hψ he hz
  have h₂ := ((s.C 102).mul s.localization).mul s.box_bound
  have h₃ := ((s.C 4).mul ((s.power 1000000000000).pow 2)).mul
    ((h₂.pow 2).mul ((s.axis.pow 1601).mul s.volume_bound))
  have hm : 𝒏*(4*𝑮₁^2*((102*𝒇*L)^2*(x^1601*𝑽))) ≤ 𝑬 :=
    (s.density.mul h₃).le (s.tolerance.mul s.total)
  refine hh.trans ?_
  change 2*Sedge.charge 𝒓 ψ 𝑰₀ + _ ≤ _
  linarith only [h₁,hm]

theorem result (c : Choice s θ p) (hn : n ≤ 𝑱)
    (pg : Thicket.Grid θ (3*𝛂) n) (pw : Plateau.Window 𝒔 p 𝒆 𝒁)
    (ha : 0 ≤ a) (hy : ample a y) (hl : -log x ≤ y^2) (ho : log (1/𝒘) ≤ y^2/2+1)
    (q : Particles s N) (hψ : State .hard N ψ) (he : kinetic ψ ≤ x^4000*𝑽) (hD : 0 < D)
    (hcost : Truncated.cost a ψ ≤ 𝒏^2*𝒘/D*𝑽)
    (ht : 0 < τ) (ht' : τ ≤ 1/10^5) (ht₀ : 𝒆 ≤ τ^3) (hdef : 𝖊 ≤ τ^10)
    (hdef' : 80*𝖊 ≤ 𝑰₁*τ^3)
    (hw : Frame (δ*𝒘) W) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hi : 𝔎)
    (hb : 𝒘 ≤ b) (hz : gap z 0 ≤ 𝑩₀) :
    (∑ k, ∑ m, ‖fourier (fun u => 𝔚 u m) k -
      (𝛤:ℂ) • (Axial.entry W m k:ℂ) • fourier (𝒈 o) k‖^2) ≤ amount*(τ/δ)*𝑹 := by
  have hg := gain_unit b o z
  have hh := parse 𝔚 𝒞 𝔜 (√𝒏) 𝛤 ((Screen.unit_sq hg.1 hg.2).trans hg.2)
  obtain ⟨hu,hv⟩ := Basil.both c hn pg pw ha hy hl ho q hψ he hD hcost ht ht' ht₀ hdef hdef' hw hδ hδ' hi o
  have h₁ := price (n:=n) (o:=o) c pw hl hw q hψ he hb hz
  refine hh.trans (le_trans (mul_le_mul_of_nonneg_left (add_le_add h₁ hu) (by norm_num)) ?_)
  have hτ : τ ≤ 1 := by linarith only [ht']
  have hr : τ ≤ τ/δ := (le_div_iff₀ hδ).mpr (mul_le_of_le_one_right ht.le hδ')
  have hs : 𝒆 ≤ τ/δ := ht₀.trans ((pow_le_of_le_one ht.le hτ (by decide : 3 ≠ 0)).trans hr)
  have hA := mul_le_mul_of_nonneg_right hs s.total.pos.le
  have hB := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr Basil.cost_pos.le) s.total.pos.le
  have hC : 𝒏*𝒟 ≤ 𝒏*(10^35*(τ/δ)*𝑽) := mul_le_mul_of_nonneg_left hv s.density.pos.le
  unfold amount
  linarith only [hA,hB,hC,mul_nonneg (div_nonneg ht.le hδ.le) s.total.pos.le]

end Aster
end Moat
