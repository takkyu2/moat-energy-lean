module

public import Moat.RulerGrid
public import Moat.RulerSelect

/-! # The chosen scales satisfy every transverse mesh requirement
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Ruler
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

variable {s : Base L x y}
namespace Choice
variable (c : Choice s θ p)
include c
theorem close :
    (𝒛).θ/4+Fringe.factor (2*(𝒛).α)*((𝒛).totalWidth+(𝒛).σ)+2*(8:ℕ)*(𝒛).u ≤
      (𝒛).θ := by
  have hu := (s.factor.mul (s.thickness.add s.floor)).add s.motion
  have h := hu.le (c.angle.div (s.C 2))
  rw [add_assoc]
  exact (add_le_add (le_refl _) h).trans (by linarith only [c.angle.pos])

theorem mesh (hl : -log x ≤ y^2) : Quill.Mesh L 𝒛 := by
  have ht := (s.C 2).mul s.cross
  have hd := s.tolerance.mul ht
  have ha := ((s.C 4).mul c.span).add s.drift
  have hw := (s.C 2).mul (s.extent.mul s.width)
  exact ⟨s.width.pos,s.width.le s.unit,s.unit.le s.extent,ht.le s.unit,s.floor.pos,
    s.narrow,((s.C (10^16)).mul hw).le (s.cross.pow 2),c.angle.pos,
    c.angle.le s.limit,c.close,s.radial.pos.le,s.delta.pos,s.subcore.le (s.delta.pow 2),
    (((s.C 20).mul s.delta).add s.motion).le c.angle,s.subcore.le s.floor,
    s.eps.le,((s.C 2).mul c.span).le hd,(ha.add s.limit).le s.cross,
    s.drift.le hd,s.shift.pos,s.shift.le (s.unit.div (s.C 20)),s.motion.le s.floor,
    s.localization.pos,s.mesh.le s.localization,s.divstep,
    (s.mesh.div s.localization).le s.floor,(((s.C 32).mul (s.C (8:ℕ))).mul s.mesh).le s.floor,
    s.decay.pos.le,s.decay.le s.unit,s.slow hl,s.mesh.le (s.decay.mul s.floor),
    s.width_mesh,s.grid⟩

end Choice

end Ruler
end Moat
