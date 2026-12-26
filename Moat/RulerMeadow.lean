module

public import Moat.RulerClimb
public import Moat.RulerNumber
public import Moat.RulerSelect
public import Moat.MeadowEdge

/-! # Resolution of the axial cap and its annular scales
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

local notation "𝑱" => ⌈y^4⌉₊
local notation "𝒂" => (𝒃*𝒘/4)
local notation "𝝉" => (16*𝒖)
local notation "𝑨" => (x^400*y^(200:ℤ))
local notation "𝑹" => (𝒏*𝑽)
set_option maxHeartbeats 600000
namespace Base
variable (s : Base L x y)
include s
theorem collar : Exact s 𝑨 0 400 200 := s.monomial _ _
end Base

namespace Choice
variable {s : Base L x y} (c : Choice s θ p)
include c

theorem caps (q : Particles s N) : Meadow.Caps L N (x^404) θ 𝑨 𝒕 := by
  have hd := s.delta
  have ht := s.cap
  have ha := s.collar
  exact ⟨⟨hd.pos,((s.C 32).mul hd).le c.tilt,c.tilt.le (s.unit.div (s.C 1000000000000)),
    ht.pos,ht.le ((s.C 16).mul (hd.pow 2)),s.unit.le (ht.mul s.box_bound),
    ((((s.C 1000000).mul c.tilt).mul ht).mul s.volume_bound).le q.number,
    q.number.le ((c.tilt.pow 2).mul s.volume_bound)⟩,
    ((s.C 8).mul c.tilt).le ha,ha.le (s.unit.div (s.C 8000)),
    ((s.C 100000000).mul ht).le (ha.pow 2),q.number.le (ht.mul s.volume_bound)⟩

theorem meadow (q : Particles s N) (hl : -log x ≤ y^2) :
    ∃ j : ℕ, (j:ℝ)+1 ≤ y^5 ∧ Meadow.Region L N j (x^404) θ 𝑨 𝒕 𝒔 𝒗 := by
  have hr := s.radial.div (s.C 8)
  obtain ⟨j,_,hj,he,hf⟩ := s.climb hl s.cap.pos (s.cap.le (s.C 3))
    (((s.C 3).mul (s.axis.pow 2000)).le s.cap)
  exact ⟨j,hj,⟨c.caps q,(c.tilt.pow 4).le s.cap,s.cap.le (c.tilt.mul hr),
    s.unit.le (hr.mul s.box_bound),s.cap.le s.radial,s.radial.le c.span,
    c.span.le c.tilt,he,hf.trans (by norm_num)⟩⟩

end Choice

end Ruler
end Moat
