module

public import Moat.WrenValue

/-! # Uniform scalar replacement on the actual grid
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Wren
open Moat.Ruler Moat.Chords Moat.Cloud Moat.Aperture Moat.Laurel Moat.Spectral Moat.Jade Moat.Onyx Moat.Shear Moat.EdgeMask
variable {L N : ℕ} [NeZero L] {x y θ p τ δ η a D : ℝ}
    {n : ℕ} {ψ : Wave (Site L)} {s : Base L x y}
local notation "𝒔" => (x^800*y^(1000000000:ℤ))
local notation "𝒗" => (p+16*𝒔)
local notation "𝑽" => volume L
local notation "𝒁" => pieces L 𝒔
local notation "𝒆" => (y^(-8:ℤ))
local notation "𝒘" => (x^800/y)
local notation "𝛂" => (y^(-100000:ℤ))
local notation "𝒖" => (x^800*y^(-2500000000:ℤ))
local notation "𝒃" => (y^(10000000:ℤ))
local notation "𝒕" => (x^1200*y^(400:ℤ))
local notation "𝒏" => x^1600
local notation "𝑱" => ⌈y^4⌉₊
local notation "𝒓" => (1+𝒆)
local notation "𝑰₁" => Contour.phaseI
local notation "𝑪" => Truncated.cost a ψ
local notation "𝔘" => primary s θ p n
local notation "𝔙" => rear s θ p n
local notation "𝑼" => Stem.input 𝒓 𝔘 ψ
local notation "𝔓" => (profile L x y)
local notation "𝖊" => Laurel.error a D y
local notation "𝜇" => Tray.distribution (Cloud.part L 𝒖) 8
set_option exponentiation.threshold 6000
set_option maxHeartbeats 800000

local notation "𝛘" => (Jade.mask L 𝒘 τ)
local notation "𝔗" => Olive.tail 𝛘 (lead s θ p n ψ)
local notation "𝑻" => Laurel.seed s θ p n
local notation "𝒀" => carrier 𝒓 θ 𝒕 𝛘 𝑻 ψ
local notation "𝒁₁" => pieces L 𝒗
local notation "𝔻" => err 𝒓 𝒏 θ 𝒕 𝒁₁ 𝛘 𝑻 𝔙 ψ

local notation "𝔅" => ((2*𝒏)^2*Relay.energy 𝒓 𝔙 ψ)
local notation "𝔐" => (∑ o, ∑ k, ‖fourier (𝒀 o) k‖^2)

local notation "𝒈" => Iris.field (s:=s) (θ:=θ) (p:=p) (n:=n) (ψ:=ψ) (τ:=τ)
local notation "𝓜" => (∑ o, ∑ k, ‖fourier (𝒈 o) k‖^2)
local notation "𝓓" => (∑ o, ∑ k, ‖fourier (𝒀 o) k-fourier (𝒈 o) k‖^2)
local notation "𝓡" => (∑ o, Maple.residual 𝒁₁ (Onyx.line 𝒓 𝒏 𝔙 ψ o) (𝒈 o))

variable {C : ℝ} {v : Site L}
local notation "𝒛" => sizes L x y θ p
local notation "𝑴" => weights (pieces L 𝒗) (pieces L (𝒔/16)) (pieces L 𝒔) 𝒛
local notation "𝒟" => Lagoon.bill 𝒓 𝒏 𝑴 𝔙 ψ (target 𝒘) 𝒈
local notation "𝓞" => Onyx.Estimate (s:=s) (θ:=θ) (p:=p) (n:=n) (ψ:=ψ) (τ:=τ)
local notation "𝛈" => y^(-50000000:ℤ)

omit [NeZero L] in
theorem rate (s : Base L x y) (hy : ample a y) (θ p : ℝ) :
    shiftPrice (sizes L x y θ p)*(128/(sizes L x y θ p).α) ≤ 𝒆^2 := by
  exact ((((s.radial_budget hy).div s.radial).pow 2).mul
    (((s.C 4).mul (s.extent.mul s.width)).pow 2) |>.mul ((s.C 128).div s.cross)).le
    (s.tolerance.pow 2)

theorem scalar (c : Choice s θ p) (hl : -log x ≤ y^2)
    (pw : Plateau.Window 𝒔 p 𝒆 𝒁) (hy : ample a y)
    (hv : Outer 𝒛 v) (ht : 𝒆 ≤ τ) (ht' : 37*τ ≤ 1)
    (hj : ∀ o k, fourier (𝒈 o) k ≠ 0 → height k ≤ 37*τ*𝒘 ∧ jac o k ≤ θ/2)
    (ζ : Site L) (o : Bool) (hk : fourier (𝒈 o) ζ ≠ 0) :
    |2*Lagoon.value 𝑴 𝒁₁ ζ v o-target 𝒘 o v| ≤ 2*τ := by
  obtain ⟨h₁,h₂⟩ := hj o ζ hk
  have h₃ : jac o ζ ≤ (𝒛).θ/32 := by
    rw [reduce_angle];linarith only [h₂,c.tilt.pos]
  have h₄ : height ζ ≤ (𝒛).w :=
    h₁.trans (mul_le_of_le_one_left s.width.pos.le ht')
  have he := Wren.value (c.mesh hl) (c.frames pw) (s.tune θ p) hv h₄ h₃ s.eps.le (rate s hy θ p)
  exact he.trans (by linarith only [ht,show 𝛈 ≤ 𝒆 from s.tolerance_integral.le s.tolerance])

theorem front_sq (c : Choice s θ p) (hl : -log x ≤ y^2)
    (pw : Plateau.Window 𝒔 p 𝒆 𝒁) (P : Site L) :
    ∑ i, Wren.send (W:=𝒁₁) (Y:=pieces L (𝒔/16)) (Z:=𝒁) (z:=𝒛) P i^2 ≤ 8 :=
  Wren.front (c.mesh hl) (c.frames pw) P

theorem back_sq (c : Choice s θ p) (hl : -log x ≤ y^2)
    (pw : Plateau.Window 𝒔 p 𝒆 𝒁) (hv : Outer 𝒛 v) (hc : 0 < C)
    (hj : ∀ o, 1 ≤ C*jac o v) (j : Bool × Axial.Label L) :
    ∑ i, Wren.receive L 𝒛 j i v ^ 2 ≤ 32*C :=
  Wren.back (c.mesh hl) (s.tune θ p) (c.frames pw) hv hc hj j.1

end Wren
end Moat
