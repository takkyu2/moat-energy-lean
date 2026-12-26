module

public import Moat.RulerCount

/-! # Fine steps, gaps and smooth windows on the torus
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

namespace Base
variable (s : Base L x y)
include s

theorem delta : Exact s (x^404) 0 404 0 := s.axis.pow _
theorem subcore : Exact s (x^1198) 0 1198 0 := s.axis.pow _
theorem decay : Exact s (y^(-10:ℤ)) 0 0 (-10) := s.power _
theorem epsilon_radius :
    Exact s (x^800*y^(1100000000:ℤ)) 0 800 1100000000 := s.monomial _ _
theorem limit : Range s (y^(-10:ℤ)*𝛂/10^9) 0 0 (-100011) (-100010) :=
  (s.decay.mul s.cross).div (s.C (10^9))

theorem divstep : 64 ≤ (64/(𝒖*L))*(𝒖*L) :=
  (div_mul_cancel₀ _ (s.shift.mul s.box_bound).pos.ne').ge

theorem log_band (hl : -log x ≤ y^2) : Range s (log (1/𝛔)) 0 0 0 4 :=
  s.unit.weaken (s.log_bounds hl).1 (s.log_bounds hl).2 (s.log_base.pow 4)

theorem slow (hl : -log x ≤ y^2) : y^(-10:ℤ)*log (1/𝛔) ≤ 1 :=
  (s.decay.mul (s.log_band hl)).le s.unit

theorem motion : Range s (2*(8:ℕ)*𝒖) 0 800 (-2500000000) (-2499999998) :=
  ((s.C 2).mul (s.C (8:ℕ))).mul s.shift

theorem drift : Range s (4*(8:ℕ)*𝒖) 0 800 (-2500000000) (-2499999998) :=
  ((s.C 4).mul (s.C (8:ℕ))).mul s.shift

theorem thickness :
    Range s (𝒔+2*(8:ℕ)*𝒖) 0 800 1000000000 1000000001 :=
  (s.radial.add s.motion).adapt

theorem grid :
    Compass.Grid L 𝛂 (y^(-10:ℤ)*𝛂/10^9)
      (𝒔+2*(8:ℕ)*𝒖+4*(8:ℕ)*Atlas.step L) (x^800*y^(1100000000:ℤ)) 𝛔 := by
  have h := s.epsilon_radius
  have hw := s.thickness.add (((s.C 4).mul (s.C (8:ℕ))).mul s.mesh)
  exact ⟨s.cross.pos,h.pos.le,h.le s.unit,((s.C 8).mul hw).le (s.cross.mul h),
    ((s.C 2).mul s.mesh).le h,s.limit.pos,s.limit.le s.cross,s.limit.le s.unit,
    ((s.C 32).mul h).le s.limit,(((s.C 8).mul (h.pow 2)).add
      ((s.C 4).mul s.mesh)).le (s.limit.mul s.floor)⟩

theorem factor : Range s (Fringe.factor (2*𝛂)) 0 0 0 200002 :=
  (s.unit.add ((s.C (10^11)).div (((s.C 2).mul s.cross).pow 2))).adapt

end Base

end Ruler
end Moat
