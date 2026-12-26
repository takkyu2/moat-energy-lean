module

public import Moat.BoughPowers

/-! # Fitting the annular charts to a quarter-periodic lattice
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bough
open Ruler LogShell
variable {N L R : ℕ} {x y β Z M : ℝ} {s : Ruler.Base N x y}
local notation "𝒘" => (x^800/y)
local notation "𝒕" => ((1+x)*x^800)
local notation "𝒏" => (x^1600)
local notation "𝒂" => (1/y^10)
local notation "𝑯" => (𝒘*y^40)
local notation "𝝆" => (𝒘*y^70)
local notation "𝒉" => (𝒘*y^500)
local notation "𝑫" => (1/y^60)
local notation "𝑪" => (y^20)
local notation "𝜺" => (1/y^4)
local notation "𝜼" => (1/y)
local notation "𝒖" => (x^20)
local notation "𝒓" => (LogShell.ratio y)
local notation "𝑬" => (𝒕^2*𝒘^3)
local notation "𝑮" => (𝒕^4*𝒘)
set_option exponentiation.threshold 5000
set_option maxHeartbeats 800000
namespace Room
variable (m : Room s L R β Z)
include m

theorem z : Ruler.Range s Z 0 0 0 1 := s.coeff Z m.knobs.one m.bounded
theorem fine : Atlas.step L ≤ x^840 :=
  (((s.C 2).mul s.pi).div m.length).le (s.axis.pow 840)
theorem block : 2*R ≤ L := by
  have hb := ((s.C 2).mul m.ramp).le m.length
  exact_mod_cast hb
theorem ramp_pos : 0 < R := by exact_mod_cast m.ramp.pos
theorem start : 0 < L := by exact_mod_cast m.length.pos

theorem frame : Bristle.Frame x L 𝒂 𝒘 := by
  have ha := threshold s
  have hv := s.unit.div ha
  exact ⟨⟨m.small,((s.C 4).mul s.axis).le ((s.C 2).mul ha),(s.C 2).le hv,
    hv.le (s.unit.div s.axis),(s.axis.pow 801).le s.width,s.width.le s.rms,m.fine⟩,
    m.box,((s.C 4).mul s.axis).le ha,ha.le (s.unit.div (s.C 8))⟩

theorem margin : 𝒂 ≤ Tube.margin β := by
  apply le_of_mul_le_mul_left _ m.knobs.pos
  exact ((m.z.mul (threshold s)).le (s.C 40)).trans m.knobs.angular

theorem thick : 1 ≤ 𝑯*L := s.unit.le ((high s).mul m.length)
end Room

variable (s)
include s
theorem distance : 2*(10^46*(𝑯/(𝒂/2))) ≤ 𝝆 :=
  ((s.C 2).mul ((s.C (10^46)).mul ((high s).div ((threshold s).div (s.C 2))))).le (spread s)
theorem short : 𝝆 < 𝒂/2 := (spread s).lt ((threshold s).div (s.C 2))
theorem deep : 𝑯 ≤ (𝒂/2)^2 := (high s).le (((threshold s).div (s.C 2)).pow 2)
theorem lower : 𝑯 ≤ 𝝆 := (high s).le (spread s)
theorem tip_span : 𝝆 ≤ 𝒖^2 := (spread s).le ((tip s).pow 2)

end Bough
end Moat
