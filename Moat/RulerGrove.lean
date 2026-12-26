module

public import Moat.RulerGrid
public import Moat.GroveRow

/-! # Exchange above the small angle threshold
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
namespace Base
variable (s : Base L x y)
include s

theorem threshold : Exact s 𝒚 0 0 (-3100000000) := s.power _
theorem grove_radius : Exact s 𝑹 0 800 1000000010 := s.monomial _ _
theorem split : Exact s 𝒂 0 800 (-3000) := s.monomial _ _

theorem groves : Compass.Grid L (𝒚/4) (𝑬*(𝒚/4)/10^9)
    (3*(𝒔*𝒚)+4*(6:ℕ)*Atlas.step L) 𝑹 𝛔 := by
  have h := s.grove_radius
  have ha := s.threshold.div (s.C 4)
  have he := (s.decay.mul ha).div (s.C (10^9))
  have ht := ((s.C 3).mul (s.radial.mul s.threshold)).add
    (((s.C 4).mul (s.C (6:ℕ))).mul s.mesh)
  exact ⟨ha.pos,h.pos.le,h.le s.unit,((s.C 8).mul ht).le (ha.mul h),
    ((s.C 2).mul s.mesh).le h,he.pos,he.le ha,he.le s.unit,
    ((s.C 32).mul h).le he,(((s.C 8).mul (h.pow 2)).add
      ((s.C 4).mul s.mesh)).le (he.mul s.floor)⟩

theorem grove (hl : -log x ≤ y^2) :
    Grove.Mesh L 6 𝒗₁ 𝑬 (𝒚/4) (3*(𝒔*𝒚)) 𝑹 𝛔 := by
  have ha := s.threshold.div (s.C 4)
  exact ⟨s.groves,s.floor.pos,s.floor.le s.unit,((s.C (10^16)).mul s.floor).le (ha.pow 2),
    ha.le s.unit,s.decay.pos.le,s.decay.le s.unit,s.slow hl,s.mesh.le (s.decay.mul s.floor),
    s.width_mesh,s.localization.pos,s.mesh.le s.localization,
    (s.mesh.div s.localization).le s.floor,(((s.C 32).mul (s.C (6:ℕ))).mul s.mesh).le s.floor⟩

end Base

end Ruler
end Moat
