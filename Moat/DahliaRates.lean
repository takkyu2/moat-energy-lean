module

public import Moat.DahliaGather
public import Moat.DahliaSupport

/-! # Uniform volume bound and vanishing exterior weight at the physical scales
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

theorem rates (c : Choice s θ p) (hR : 1 ≤ R) (hr : spans y R) :
    (∑ z ∈ 𝓖, density 𝒘 z ≤ 2000*R) ∧ (∑ z ∈ 𝓖, density 𝑩₀ z ≤ 𝒆) := by
  have hm := (s.fixed hr).mul s.width
  have hb := s.extent.mul s.width
  have hθ := ((s.C 4).mul c.tilt).le (s.unit.div (s.C 2))
  have hw := s.width.pos
  have h₁ : √(4*θ) ≤ 𝜈₀ :=
    (sqrt_le_iff.mpr ⟨(s.power (-40)).pos.le,
      ((s.C 4).mul c.tilt).le ((s.power (-40)).pow 2)⟩)
  have h₂ : 1/(L:ℝ) ≤ 𝜈₀ := (s.unit.div s.box_bound).le (s.power (-40))
  have h₃ : 8*(𝜈₀+𝜈₀) ≤ 𝒆/2 :=
    ((s.C 8).mul ((s.power (-40)).add (s.power (-40)))).le (s.tolerance.div (s.C 2))
  have hh : 8*(√(4*θ)+1/L) ≤ 𝒆/2 :=
    (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : (0:ℝ) ≤ 8)).trans h₃
  constructor
  · refine (sum_le s.width.pos (s.unit.le (s.width.mul s.box_bound)) hm.pos
      (s.unit.le (hm.mul s.box_bound)) hθ o).trans ?_
    rw [←mul_assoc,mul_div_cancel_right₀ _ hw.ne']
    linarith only [hh,hR,s.eps_le]
  refine (sum_le hb.pos (s.unit.le (hb.mul s.box_bound)) hm.pos
    (s.unit.le (hm.mul s.box_bound)) hθ o).trans ?_
  have he := (((s.C 1024).mul hm).div hb).le (s.tolerance.div (s.C 2))
  linarith only [he,hh]

theorem uniform (c : Choice s θ p) (hR : 1 ≤ R) (hr : spans y R)
    {A : ℝ} (ha : 0 ≤ A) (F : 𝑲 → ℝ) (hF : ∀ z, 𝓣 z = 0 → F z = 0)
    (hf : ∀ z, F z ≤ A) :
    (∑ z, density 𝒘 z * F z) ≤ 2000*R*A := by
  have hb := le_mul_of_one_le_left s.width.pos.le hR
  have hb' := ((s.fixed hr).mul s.width).le c.tilt
  have hs (z : 𝑲) (hz : z ∉ 𝓖) : density 𝒘 z * F z = 0 := by
    have hx : ¬region 𝓑 θ o z := fun h => hz (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [hF z (quiet c hb hb' hx).1,mul_zero]
  rw [←sum_subset (subset_univ 𝓖) (fun z _ => hs z)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (rates (o:=o) c hR hr).1 ha)
  rw [sum_mul]
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hf z) (density_pos s.width.pos z).le

end Dahlia
end Moat
