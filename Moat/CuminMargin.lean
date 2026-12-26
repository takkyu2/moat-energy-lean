module

public import Moat.CuminReplace

/-! # Quantitative separation margins for the physical scales
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cumin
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


open Moat.Shear
variable {C α B : ℝ} {β : Transfer.Point → ℝ}
local notation "𝒳" => Cloud.part L 𝒖
local notation "𝜇" => Fennel.kernel L 𝒘
local notation "𝜹" => (2*((12:ℕ):ℝ)*𝒖)
local notation "𝜀" => (C*(12*(4*𝜹+28*(δ*𝒘))/𝒘))
local notation "𝖋" => (fun m => Dill.blend 𝒳 12 (Dill.raw C 𝒘 θ β o m))
local notation "𝑾" => pieces L (δ*𝒘)
local notation "𝓡" => (Fennel.signal 𝒓 (0:𝑰) 𝒮 𝒗₁ 𝓑 θ o 𝔘)
local notation "𝓕" => (Dahlia.model 𝓑 𝑩₀ o W (𝒈 o))
local notation "𝓞" => (Fennel.output 𝒏 𝜇 W 𝖋 (Aster.window 𝒗₁ 𝓑 θ o) 𝔘)
local notation "𝓠" => (Ginkgo.transport 𝒓 (0:𝑰) (Rowan.low 𝒮) 𝓞)
local notation "𝖆" => ((4*𝒏:ℝ):ℂ)
local notation "𝖒" => Fennel.model W 𝖋 (𝒈 o)
local notation "𝖎" => ideal 𝒘 β o (𝒈 o)
local notation "𝖚" => (Fennel.quota (9*C) (Fennel.overhead C δ (Fennel.penalty C R)))

local notation "𝒅₁" => (1/(2*C))
local notation "𝑺₁" => (Ribbon.Scale x L α B 𝒘)

omit [NeZero L] in
theorem margins (c : Choice s θ p) (hc : spans y C) :
    C ≤ 1/x ∧ C*𝒘 ≤ 1/16 ∧ θ ≤ x^360 ∧ 4*x^350 ≤ 1/8 ∧ 9*(C*𝒘) ≤ θ ∧
    2*C*(𝒘/(8*C)+𝒘/(16*C)+4*x^350*(4*(C*𝒘))) ≤ 𝒘 ∧ 𝜹 ≤ 𝒘/(16*C) := by
  have h := s.fixed hc
  have hp := h.mul s.width
  have hu := (s.C 4).mul (s.axis.pow 350)
  have hv := s.width.div ((s.C 16).mul h)
  have ht := (hu.mul ((s.C 4).mul hp)).le hv
  refine ⟨h.le (s.unit.div s.axis),hp.le (s.unit.div (s.C 16)),c.tilt.le (s.axis.pow 360),
    hu.le (s.unit.div (s.C 8)),((s.C 9).mul hp).le c.tilt,?_,?_⟩
  · have ha := h.pos
    have hh := mul_le_mul_of_nonneg_left
      (add_le_add (le_refl (𝒘/(8*C)+𝒘/(16*C))) ht) ((s.C 2).mul h).pos.le
    have hn := s.width.pos
    exact hh.trans (by
      rw [show 2*C*(𝒘/(8*C)+𝒘/(16*C)+𝒘/(16*C)) = 𝒘/2 from by field_simp;ring]
      linarith only [hn])
  push_cast
  exact (((s.C 2).mul (s.C 12)).mul s.shift).le hv

theorem window (s : Base L x y) (hd : spans y δ) : Frame (δ*𝒘) 𝑾 := by
  have h := (s.fixed hd).mul s.width
  exact Pane.frame h.pos (h.le (s.unit.div (s.C 20))) (s.unit.le (h.mul s.box_bound))

theorem sampled (c : Choice s θ p) (hL : 4 ∣ L)
    (h : Dill.Tame C β) (hs : 𝑺₁) (hc : spans y C) :
    (∀ m k u, 𝖋 m k u ≠ 0 → Dill.Zone C 𝒘 θ o m k u) ∧
    (∀ m k u, |𝖋 m k u| ≤ C) := by
  obtain ⟨h₁,h₂,h₃,_,h₄,h₅,h₆⟩ := margins c hc
  have hu := Vane.inside (L:=L) s.shift.pos (s.shift.le (s.unit.div (s.C 20)))
  exact ⟨fun _ _ _ => Dill.zone hL hs h h₁ (by linarith only [h₂]) h₃ h₄ h₅ hu h₆,
    fun _ _ _ => Dill.bounded h (Tray.part_pos s.shift.pos (s.shift.le s.unit)) hu ..⟩

end Cumin
end Moat
