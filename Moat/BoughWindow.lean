module

public import Moat.BoughFrame
public import Moat.ArcFillGrid
public import Moat.ScatterWindow

/-! # The regular and endpoint scattering windows at the corrected logarithm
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

theorem window : Scatter.Range L 𝒓 (4*y) (𝒂/2) 𝑪 𝜺 𝑯 𝒉 𝑫 := by
  have ha := (threshold s).div (s.C 2)
  have hc := Bough.slope s
  have hk := (s.C 4).mul s.log_base
  have hε := Bough.trim s
  have hu := hε.mul (edge s)
  have he := ((s.C 2).mul s.pi).div m.length
  refine ⟨m.box,ratio_pos s.one,ratio_lt s.one,s.unit.le hk,ha.pos,ha.le s.unit,
    s.unit.le hc,(hk.add (s.C 4)).le (hc.mul ha),hε.pos,hε.le (s.unit.div (s.C 2)),
    (((s.C 3).mul hk).mul hε).le s.unit,?_,(high s).pos,(high s).le hu,
    he.le ((Bough.gap s).mul (edge s)),((s.C 2).mul he).le hu,
    ((s.C 4).mul (edge s)).le (outer s),(((s.C 4).mul hc).mul (outer s)).le ha,
    (((s.C 2).mul (hc.pow 2)).mul (outer s)).le hε⟩
  rw [mul_add,mul_one]
  exact le_sub_iff_add_le'.mp
    (((ratio_bound s).mul ((s.C 6).mul hε)).le (Bough.gap s))

theorem grid [NeZero L] : ArcFill.Grid L β Z 𝒉 𝑫 𝑯 (8*𝑪) 𝝆 :=
  ⟨m.knobs,m.box,(high s).pos,m.thick,lower s,(spread s).le (edge s),
    (edge s).le (outer s),((m.z.pow 3).mul (outer s)).le s.unit,
    (((s.C 2).mul (((s.C 2).mul s.pi).div m.length)).mul m.z).le (edge s),
    s.unit.le ((s.C 8).mul (Bough.slope s))⟩

end Room

end Bough
end Moat
