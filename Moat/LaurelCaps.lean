module

public import Moat.LaurelFields
public import Moat.LaurelBound
public import Moat.BirchPrimary

/-! # The two independent caps and the smoothed test at the selected scales
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Laurel
open Moat.Ruler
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

set_option maxHeartbeats 1600000 in
theorem aligned (c : Choice s θ p) (pw : Plateau.Window 𝒔 p 𝒆 𝒁)
    (hl : -log x ≤ y^2) (n : ℕ) (ψ : Wave (Site L)) :
    ∀ u, Ray.aligned (Stem.input 𝒓 (primary s θ p n) ψ u) := by
  have hh := Birch.first (ψ:=ψ) (z:=𝒛) (v:=𝒗) (Y:=pieces L (𝒔/16))
    (R:=x^800*y^(1000000090:ℤ)) (w:=𝒘₁) (β:=𝜷) (β₀:=𝜷₀)
    (t:=𝒕₁) (t₀:=𝒕) (a₀:=𝒂₀) (g₀:=𝒏) (b:=𝒃₁) (c:=𝒄)
    (r:=𝒓) (n:=n) (h₀:=s.density.pos) (hc:=s.level.pos) (ha₀:=s.private_mass.pos)
  rw [reduce_angle] at hh
  exact (hh (c.mesh hl) (c.frames pw) le_rfl
    s.stretch s.tiny_cap s.cap.pos (s.unit.le (s.cap.mul s.box_bound))
    (((s.C 20).mul s.delta).le c.tilt) c.mass).2.2.1

theorem loss_nonneg (c : Choice s θ p) (pw : Plateau.Window 𝒔 p 𝒆 𝒁)
    (hl : -log x ≤ y^2) : 0 ≤ 𝔏 :=
  (div_nonneg (Hazel.gap_nonneg s.width.pos 𝔓 𝑼) (by norm_num)).trans
    (Hazel.loss_lower s.width.pos 𝔓 (aligned c pw hl n ψ)).1

set_option maxHeartbeats 1800000 in
theorem caps (c : Choice s θ p) (pw : Plateau.Window 𝒔 p 𝒆 𝒁)
    (hl : -log x ≤ y^2) (q : Particles s N) (hψ : State .hard N ψ) :
    (4*Ray.quota 𝒓 𝔘 ψ ≤ (1+2*𝒆)*𝑽) ∧
    (4*𝒏*Relay.energy 𝒓 𝔙 ψ ≤ (1+9*𝒆)*𝑽) := by
  have hh := Sorrel.clip (N:=N) (ψ:=ψ) (ε:=𝒆) (z:=𝒛) (v:=𝒗) (Y:=pieces L (𝒔/16))
    (R:=x^800*y^(1000000090:ℤ)) (w:=𝒘₁) (β:=𝜷) (β₀:=𝜷₀)
    (t:=𝒕₁) (t₀:=𝒕) (a₀:=𝒂₀) (g₀:=𝒏) (b:=𝒃₁) (c:=𝒄)
    (r:=𝒓) (n:=n) (h₀:=s.density.pos) (hc:=s.level.pos) (ha₀:=s.private_mass.pos)
  rw [reduce_angle] at hh
  obtain ⟨h₁,h₂⟩ := hh (c.mesh hl) (c.frames pw) le_rfl (c.span.le (s.unit.div (s.C 1600)))
    s.stretch s.tiny_cap s.cap.pos (s.unit.le (s.cap.mul s.box_bound))
    (((s.C 20).mul s.delta).le c.tilt) c.mass
    hψ s.eps s.local_weight.pos c.escort_loss
  have he : 𝒆^2 ≤ 𝒆 := by nlinarith only [s.eps,s.eps_le]
  have hv := volume_pos L
  constructor
  · have hx : 0 ≤ Sorrel.mismatch 𝒓 𝒏 (0:Fin 9) 𝓟 𝔘 𝔙 ψ := Sorrel.mismatch_nonneg
    apply le_of_mul_le_mul_left _ s.density.pos
    change 4*𝒏*Ray.quota 𝒓 𝔘 ψ + Sorrel.mismatch 𝒓 𝒏 (0:Fin 9) 𝓟 𝔘 𝔙 ψ/2 ≤
      (N:ℝ)+𝒆^2*𝑹 at h₁
    linarith only [h₁,hx,q.high,mul_le_mul_of_nonneg_right he (mul_pos s.density.pos hv).le]
  exact h₂.trans (mul_le_mul_of_nonneg_right (by linarith only [he]) hv.le)

theorem total_bound (c : Choice s θ p) (pw : Plateau.Window 𝒔 p 𝒆 𝒁)
    (hl : -log x ≤ y^2) (q : Particles s N) (hψ : State .hard N ψ) :
    4*𝔜 ≤ (2+11*𝒆)*𝑽 := by
  obtain ⟨h₁,h₂⟩ := caps (n:=n) c pw hl q hψ
  unfold total
  linarith only [h₁,h₂]

set_option maxHeartbeats 1800000 in
theorem deviation_bound (c : Choice s θ p) (pw : Plateau.Window 𝒔 p 𝒆 𝒁)
    (hl : -log x ≤ y^2) (q : Particles s N) (hψ : State .hard N ψ)
    {σ : Site L → ℝ} (hσ : Sieve.Bounded σ) :
    deviation s θ p n ψ σ ≤ 2*10^15*𝒏*((2+11*𝒆)*𝑽 - 4*𝔜) +
      96*𝒏*Olive.tail σ (lead s θ p n ψ) := by
  have hh := Olive.clip (N:=N) (ψ:=ψ) (ε:=𝒆) (σ:=σ) (z:=𝒛) (v:=𝒗) (Y:=pieces L (𝒔/16))
    (R:=x^800*y^(1000000090:ℤ)) (w:=𝒘₁) (β:=𝜷) (β₀:=𝜷₀)
    (t:=𝒕₁) (t₀:=𝒕) (a₀:=𝒂₀) (g₀:=𝒏) (b:=𝒃₁) (c:=𝒄)
    (r:=𝒓) (n:=n) (h₀:=s.density.pos) (hc:=s.level.pos) (ha₀:=s.private_mass.pos)
  rw [reduce_angle] at hh
  exact hh (c.mesh hl) (c.frames pw) le_rfl (c.span.le (s.unit.div (s.C 1600)))
    s.stretch s.tiny_cap s.cap.pos (s.unit.le (s.cap.mul s.box_bound))
    (((s.C 20).mul s.delta).le c.tilt) c.mass
    hψ s.eps s.local_weight.pos c.escort_loss s.eps_le q.high hσ

end Laurel
end Moat
