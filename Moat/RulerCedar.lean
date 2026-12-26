module

public import Moat.RulerFrames
public import Moat.RulerGrove
public import Moat.CedarBands

/-! # One set of scales for both exchanged transverse estimates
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

local notation "𝒚" => (y^(-3100000000:ℤ))
local notation "𝑹" => (x^800*y^(1000000010:ℤ))
local notation "𝑬" => (y^(-10:ℤ))
local notation "𝒂" => (x^800*y^(-3000:ℤ))
local notation "𝒗₁" => (64/(𝒖*L))
namespace Choice
variable [NeZero L] {s : Base L x y} (c : Choice s θ p)
include c

theorem layout : Cedar.Layout L θ θ 𝒔 𝛔 𝒖 𝛔 :=
  ⟨s.frame,s.radial.le (s.unit.div (s.C 1000)),s.radial.le c.tilt,
    ((s.C 2).mul c.tilt).le (s.unit.div (s.C 4)),s.radial.le c.tilt,
    ((s.C 3).mul s.floor).le s.radial,s.shift.pos,s.shift.le (s.unit.div (s.C 20)),
    ((s.C 48).mul s.shift).le s.floor,le_rfl,s.width_mesh⟩

theorem bands (hl : -log x ≤ y^2) :
    Cedar.Bands L θ 𝒔 𝒖 𝛔 𝒂 𝒗₁ 𝑬 𝑹 (x^404) (x^1198) 𝒚 𝒎 (3*𝛂) := by
  have h := s.radial
  have he := s.energy
  have hd := ((s.C 2).mul (s.C (6:ℕ))).mul s.shift
  exact ⟨c.layout,he.pos,s.unit.le (he.mul s.box_bound),he.le (h.mul c.tilt),
    ((s.C (10^50)).mul h).le c.tilt,(h.pow 2).le (c.tilt.pow 3),
    ((s.C 3).mul s.cross).le (s.unit.div (s.C 64)),(h.mul c.tilt.sqrt).le s.split,
    (h.mul s.floor).le (s.split.pow 2),s.threshold.pos,(h.mul s.threshold).le s.floor,
    ((s.C 96).mul h).le s.grove_radius,((s.C 40).mul s.delta).lt s.threshold,
    ((s.C 24).mul c.tilt).le ((s.decay.mul (s.threshold.div (s.C 4))).div (s.C (10^9))),
    s.delta.pos,s.subcore.le (s.delta.pow 2),s.subcore.le s.floor,s.grove hl,
    s.divstep,((s.C 1100).mul hd).le s.floor⟩

end Choice

end Ruler
end Moat
