module

public import Moat.DahliaMoments

/-! # Quantitative recovery of the trimer after summing every displacement
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Dahlia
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
local notation "𝔘" => Sedge.column s θ p n W o ψ 𝒇 𝑮₁
local notation "𝔚" => Sedge.wave s θ p n W o ψ 𝒇 𝑮₁ 𝑻
local notation "𝔜" => (fun k m => (Axial.entry W m k:ℂ) • fourier (𝒈 o) k)
local notation "𝛤" => (gain b o z)
set_option maxHeartbeats 2300000

variable {R : ℝ}
local notation "𝑱₀" => Axial.Label L
local notation "𝓑" => (R*𝒘)

local notation "𝓣" => (fun j => Sedge.wave s θ p n W o ψ 𝒇 𝑮₁
  (Aster.take 𝒮 𝒗₁ (R*𝒘) θ o j))
local notation "𝓖" => Dahlia.zone L (R*𝒘) θ o

local notation "𝕋" => bundle 𝒘 𝓣

def gate (b h : ℝ) (o : Bool) (z : 𝑲) := if gap z 0 ≤ h then gain b o z else 0

def model {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b h : ℝ) (o : Bool) (W : Finset 𝑲) (Y : 𝑲 → E) (z k m : 𝑲) :=
  (gate b h o z:ℂ) • (Axial.entry W m k:ℂ) • fourier Y k

def distSq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : 𝑲 → 𝑲 → 𝑲 → E) (F : 𝑲 → 𝑲 → 𝑲 → E) (z : 𝑲) :=
  ∑ k, ∑ m, ‖fourier (fun u => U z u m) k - F z k m‖^2

def constant (R : ℝ) := 2000*R*Aster.amount + 5

local notation "𝓕" => model 𝓑 𝑩₀ o W (𝒈 o)

theorem result (c : Choice s θ p) (hn : n ≤ 𝑱)
    (pg : Thicket.Grid θ (3*𝛂) n) (pw : Plateau.Window 𝒔 p 𝒆 𝒁)
    (ha : 0 ≤ a) (hy : ample a y) (hl : -log x ≤ y^2) (ho : log (1/𝒘) ≤ y^2/2+1)
    (q : Particles s N) (hψ : State .hard N ψ) (he : kinetic ψ ≤ x^4000*𝑽) (hD : 0 < D)
    (hcost : Truncated.cost a ψ ≤ 𝒏^2*𝒘/D*𝑽)
    (ht : 0 < τ) (ht' : τ ≤ 1/10^5) (ht₀ : 𝒆 ≤ τ^3) (hdef : 𝖊 ≤ τ^10)
    (hdef' : 80*𝖊 ≤ 𝑰₁*τ^3)
    (hw : Frame (δ*𝒘) W) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hi : 𝔎)
    (hR : 1 ≤ R) (hr : spans y R) :
    (∑ z, density 𝒘 z * distSq 𝓣 𝓕 z) ≤ constant R * (τ/δ) * 𝑹 := by
  have hb := le_mul_of_one_le_left s.width.pos.le hR
  have hh := s.width.le (s.extent.mul s.width)
  have hn₀ := s.total.pos
  have ha' := Aster.amount_pos
  have hu (z : 𝑲) (hz : z ∉ 𝓖) : distSq 𝓣 𝓕 z = 0 := by
    have hx : ¬region 𝓑 θ o z := fun h => hz (mem_filter.mpr ⟨mem_univ _,h⟩)
    obtain ⟨h₁,h₂⟩ := quiet (n:=n) (W:=W) (ψ:=ψ) c hb (((s.fixed hr).mul s.width).le c.tilt) hx
    have h₃ : 𝓣 z = 0 := h₁
    simp only [distSq,model,gate,h₃,h₂,ite_self]
    simp [fourier]
  have hv (z : 𝑲) (hz : gap z 0 ≤ 𝑩₀) :
      distSq 𝓣 𝓕 z ≤ Aster.amount*(τ/δ)*𝑹 := by
    simp only [distSq,model,gate,ite_eq_left hz]
    exact Aster.result c hn pg pw ha hy hl ho q hψ he hD hcost ht ht' ht₀ hdef hdef' hw hδ hδ' hi hb hz
  have hk (z : 𝑲) (hz : 𝑩₀ < gap z 0) : distSq 𝓣 𝓕 z ≤ 5*𝑹 := by
    simp only [distSq,model,gate,ite_eq_right hz.not_ge,Complex.ofReal_zero,zero_smul,sub_zero]
    rw [parseval_sum]
    exact (Aster.uniform c pw hl hw q hψ).1
  have hm := rates (o:=o) c hR hr
  refine (gather s.width.pos hh (by positivity) (by positivity) hm.1 hm.2
    (distSq 𝓣 𝓕) hu hv hk).trans ?_
  have ht₁ : τ ≤ 1 := by linarith only [ht']
  have hτ : 𝒆 ≤ τ/δ := ht₀.trans ((pow_le_of_le_one ht.le ht₁ (by decide : 3 ≠ 0)).trans
    ((le_div_iff₀ hδ).mpr (mul_le_of_le_one_right ht.le hδ')))
  unfold constant
  linarith only [mul_le_mul_of_nonneg_right hτ hn₀.le]

end Dahlia
end Moat
