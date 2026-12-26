module

public import Moat.RulerGrid
public import Moat.MicaTune

/-! # Tolerance and cutoffs for the integral comparison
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

local notation "𝛈" => y^(-50000000:ℤ)
local notation "𝛒" => y^(-600000000:ℤ)
local notation "𝚫" => y^(-610000000:ℤ)
local notation "𝑯" => y^(11000000:ℤ)
local notation "𝑹" => (x^800*y^(1000000090:ℤ))
local notation "𝛋" => y^(100:ℤ)
local notation "𝒀" => pieces L (𝒔/16)
local notation "𝑩" => y^(100:ℤ)
namespace Base
variable (s : Base L x y)
include s

theorem tolerance_integral : Exact s 𝛈 0 0 (-50000000) := s.power _
theorem accuracy : Exact s 𝛒 0 0 (-600000000) := s.power _
theorem displacement : Exact s 𝚫 0 0 (-610000000) := s.power _
theorem envelope : Exact s 𝑯 0 0 11000000 := s.power _

theorem fiber : Fiber.Mesh L 𝛂 (𝒃+1) 𝒘 𝛒 := by
  have hb := s.extent.add s.unit
  have ht := (s.C 2).mul s.mesh
  have hd := (hb.mul s.width).add ht
  exact ⟨s.cross.pos,s.width.pos,hb.pos,((s.C 8).mul hd).le (s.cross.pow 2),
    ((s.C 2).mul hd).le (s.accuracy.mul s.cross),
    ((s.C 4).mul s.mesh).le (s.accuracy.mul s.width),ht.le s.accuracy⟩

theorem tune (θ p : ℝ) : Mica.Tune L (sizes L x y θ p) 𝛈 𝛒 𝚫 𝑯 := by
  have hd := s.displacement
  have ha := s.envelope
  have hb := s.extent.add s.unit
  have hc := s.tolerance_integral
  exact ⟨s.fiber,⟨hd.pos,((s.C 2).mul hd).le s.unit,
    ((s.C 4).mul hd).le ((s.C 2).mul s.cross),((s.C 2).mul hd).le s.accuracy⟩,
    s.motion.le (hd.mul s.width),(s.C 16).le ha,(ha.mul s.accuracy).le s.unit,
    (s.C 2).le (ha.mul s.cross),(hb.add s.unit).le ha,((ha.pow 45).mul s.accuracy).le hc,
    hc.pos,(hc.mul ((s.unit.add hb).pow 2)).le s.unit,
    ((s.floor.div s.width).pow 2).le s.cross⟩
end Base

end Ruler
end Moat
