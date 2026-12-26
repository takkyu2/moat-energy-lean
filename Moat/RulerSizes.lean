module

public import Moat.RulerBounds
public import Moat.QuillMesh

/-! # Explicit powers for the mesh and the cap
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Ruler
open Moat.Quill
def sizes (L : ℕ) (x y θ p : ℝ) : Size where
  w := x^800/y
  B := y^(10000000:ℤ)
  α := y^(-100000:ℤ)
  σ := x^800*y^(-2000000000:ℤ)
  θ := 32*θ
  δ := x^404
  h₀ := x^1198
  s := x^800*y^(1000000000:ℤ)
  p := p
  ε := y^(-8:ℤ)
  u := x^800*y^(-2500000000:ℤ)
  d := 64/((x^800*y^(-2500000000:ℤ))*L)
  t := x^800*y^(1000000000:ℤ)
  e := y^(-10:ℤ)
  ρ := x^800*y^(1100000000:ℤ)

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

theorem monomial (n : ℕ) (i : ℤ) :
    Exact s (x^n*y^i) 0 n i := by
  have he : key 0 n i = ((rad.mul n).plus (.tick i)) := by
    simp [key,rad,Rank.mul,Rank.tick,Rank.plus]
  unfold Exact Range
  rw [he]
  have hp : Band s (y^i) (.tick i) (.tick i) := ⟨(s.value_tick i).le,(s.value_tick i).ge⟩
  exact (s.axis.pow n).mul hp

theorem density : Exact s 𝒏 0 1600 0 := s.axis.pow 1600
theorem width : Exact s 𝒘 0 800 (-1) := (s.axis.pow 800).div s.log_base
theorem radial : Exact s 𝒔 0 800 1000000000 := s.monomial _ _
theorem aperture : Exact s 𝒅 0 400 (-1000) := s.monomial _ _
theorem floor : Exact s 𝛔 0 800 (-2000000000) := s.monomial _ _
theorem shift : Exact s 𝒖 0 800 (-2500000000) := s.monomial _ _
theorem cross : Exact s 𝛂 0 0 (-100000) := s.power _
theorem extent : Exact s 𝒃 0 0 10000000 := s.power _
theorem tolerance : Exact s 𝒆 0 0 (-8) := s.power _
theorem cap : Exact s 𝒕 0 1200 400 := s.monomial _ _
theorem population : Range s 𝜈 0 800 0 1 := (s.C 2).mul (s.axis.pow 800)
theorem energy : Range s 𝒎 0 1200 0 1 := (s.C 2).mul (s.axis.pow 1200)

theorem localization : Range s (64/(𝒖*L)) (-1) (-800) 2500000000 2500000001 :=
  (s.C 64).div (s.shift.mul s.box_bound)

theorem rms : Exact s (x^800) 0 800 0 := s.axis.pow _
theorem eps : 0 < 𝒆 := s.tolerance.pos
theorem eps_le : 𝒆 ≤ 1 := s.tolerance.le s.unit
theorem narrow : 𝛔 ≤ 𝒘 := s.floor.le s.width
theorem width_mesh : 1 ≤ 𝛔*L := s.unit.le (s.floor.mul s.box_bound)
theorem sub : 10^11 ≤ x^1198*L := (s.C (10^11)).le ((s.axis.pow 1198).mul s.box_bound)
theorem tiny_cap : 𝒕 ≤ x^1198 := s.cap.le (s.axis.pow 1198)

end Base

end Ruler
end Moat
