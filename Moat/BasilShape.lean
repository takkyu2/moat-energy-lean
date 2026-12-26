module

public import Moat.BasilPrepare

/-! # Trace and orthogonality of the copied ports
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Basil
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

local notation "𝒳" => Cloud.part L 𝒖
local notation "𝒴" => Aperture.disk L p
local notation "𝒲" => Aperture.disk L 𝒗
local notation "𝒁₁" => pieces L (10*𝒗)
local notation "𝒗₁" => pieces L 𝒗
local notation "𝑾₁" => pieces L (8*(10*𝒗))
local notation "𝛘" => Roving.pad 𝒁₁ 𝑾₁ (10*𝒗)
local notation "𝒇₀" => Axial.core (L:=L) θ 𝒕
local notation "𝒈" => (Cedar.sleeve L θ 𝒖 𝛔 - 𝒇₀)
local notation "𝑼" => Bower.list 𝒳 8 𝒁 𝒴 𝒲 θ (3*𝛂) 𝒔 𝒘₁ n
local notation "𝑭₀" => Vane.far 𝒳 8 (3*𝛂) (𝒃*𝒘/2)
local notation "𝓏" => Sap.capSize 𝒛 𝒕
local notation "𝑪" => Axial.clip 𝒗₁ θ 𝒕
local notation "𝖊" => Furrow.shield 𝒗₁ 𝓏 𝜷
local notation "𝜇" => Tray.distribution 𝒳 8
local notation "𝑸" => Vane.high 𝒳 8 (2*𝛂) 𝒃 𝒘 𝒴 𝒲 𝜇 𝑭₀
local notation "𝒬" => Roving.grid 𝒁₁ 𝑸
local notation "𝒮" => edges L (16*(x^404)^2) (x^1198)
local notation "𝚽" => Aegis.rear 𝒇 𝒓 𝒕₁ (0:Fin 9) 1 2 3 4 5 𝑪 𝖊 𝒬 𝒇₀ 𝒮
    s.density.pos s.level.pos
local notation "𝔸" => Escort.send 𝒓 𝜷₀ 𝒃₁ (6:Fin 9) 7 8 𝑾₁ 𝒇₀ 𝒈 𝑼 s.private_mass.pos 6 𝒇₀
local notation "𝔹" => Escort.send 𝒓 𝜷₀ 𝒃₁ (6:Fin 9) 7 8 𝑾₁ 𝒇₀ 𝒈 𝑼 s.private_mass.pos 7 𝒈


variable {ψ : Wave (Site L)}
local notation "𝑺" => Laurel.seed s θ p n
local notation "𝑷₀" => Receiver.port 𝒓 (0:Fin 9) 𝑪
local notation "𝑸₀" => Receiver.port 𝒓 (1:Fin 9) 𝑪
local notation "𝑹₀" => Mirror.record 𝑰 𝒓 ψ
local notation "𝒗₀" => (fun u => 𝑺 u 𝑹₀)
local notation "𝓦" => Wave (Space 𝑰 (Site L))
set_option maxHeartbeats 1800000

theorem clip_area {W : Finset (Site L)} {r t : ℝ} (hw : Frame r W)
    (hθ : 0 < θ) (hθ' : 2*θ ≤ 1/4) (ht : t ≤ 1/4) :
    ∑ j, Spectral.area (Axial.clip W θ t j) = Spectral.area (Axial.core (L:=L) θ t) := by
  unfold Spectral.area
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [←Axial.core_sq hθ hθ' ht,Fintype.sum_prod_type]
  simp only [Axial.clip,Axial.list,mul_pow,←mul_sum,Axial.double_sum hw,mul_one]
  rfl

theorem split (c : Choice s θ p) (pw : Plateau.Window 𝒔 p 𝒆 𝒁)
    (hl : -log x ≤ y^2) (i : Fin 9) (u : Site L) :
    Mimosa.Parallel (Receiver.port 𝒓 i 𝑪 u) := by
  have hf := Furrow.distinct (Sap.smaller (c.mesh hl) s.tiny_cap)
    (Sap.smaller_frame (c.frames pw))
  change Receiver.disjoint (Axial.clip 𝒗₁ ((𝒛).θ/32) 𝒕) at hf
  rw [reduce_angle] at hf
  exact fun o => Receiver.split_apart s.stretch hf i u o (!o) (by cases o <;> decide)

theorem trace (c : Choice s θ p) (pw : Plateau.Window 𝒔 p 𝒆 𝒁)
    (hl : -log x ≤ y^2) (i : Fin 9) (u : Site L) :
    Guard.trace (Receiver.port 𝒓 i 𝑪 u) ≤ 𝒄 := by
  have hh : 20*(𝒛).δ ≤ (𝒛).θ/32 := by
    rw [reduce_angle]
    exact ((s.C 20).mul s.delta).le c.tilt
  have hf := Birch.area (c.mesh hl) s.tiny_cap s.cap.pos
    (s.unit.le (s.cap.mul s.box_bound)) hh
  have ht := Sap.angle_cap (c.mesh hl)
  have hl₀ : 0 < (𝒛).θ/32 := by have := (c.mesh hl).tip;positivity
  rw [reduce_angle] at hf ht hl₀
  refine (Receiver.trace s.stretch i ?_ u).trans c.mass
  rw [clip_area (c.frames pw).axial hl₀ ht (s.cap.le (s.unit.div (s.C 4)))]
  exact hf

theorem joint {τ : ℝ} (c : Choice s θ p) (pw : Plateau.Window 𝒔 p 𝒆 𝒁)
    (hl : -log x ≤ y^2) (he : 𝒆 ≤ τ^3) (ht : τ ≤ 1) (u : Site L) :
    Guard.trace (𝑷₀ u) + Guard.trace (𝑸₀ u) ≤ τ^2*𝒏 := by
  refine (add_le_add (trace c pw hl 0 u) (trace c pw hl 1 u)).trans ?_
  rw [←two_mul]
  have h₁ : τ^3 ≤ τ^2 := by linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg τ)]
  exact (((s.C 2).mul s.level).le (s.tolerance.mul s.density)).trans
    (mul_le_mul_of_nonneg_right (he.trans h₁) s.density.pos.le)

end Basil
end Moat
