module

public import Moat.RulerSizes
public import Moat.BristleFrame
public import Moat.ShellKnobs

/-! # Simultaneous powers for the logarithmic window and physical box
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bough
open Ruler LogShell
variable {N L R : ℕ} {x y β Z M : ℝ}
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
structure Room (s : Ruler.Base N x y) (L R : ℕ) (β Z : ℝ) : Prop where
  small : Drift.Small x
  knobs : Constants β Z 256
  bounded : Z ≤ y
  timing : |𝒕^2/𝒘^2/2-log (1/𝒘)| ≤ 1
  box : 4 ∣ L
  length : Ruler.Range s (L:ℝ) 0 (-860) 0 2
  ramp : Ruler.Range s (R:ℝ) 0 (-820) 0 2

variable (s : Ruler.Base N x y)
include s
theorem tone : Ruler.Range s 𝒕 0 800 0 1 := (s.unit.add s.axis).mul s.rms
theorem threshold : Exact s 𝒂 0 0 (-10) := s.unit.div (s.log_base.pow 10)
theorem high : Exact s 𝑯 0 800 39 := s.width.mul (s.log_base.pow 40)
theorem spread : Exact s 𝝆 0 800 69 := s.width.mul (s.log_base.pow 70)
theorem edge : Exact s 𝒉 0 800 499 := s.width.mul (s.log_base.pow 500)
theorem outer : Exact s 𝑫 0 0 (-60) := s.unit.div (s.log_base.pow 60)
theorem slope : Exact s 𝑪 0 0 20 := s.log_base.pow 20
theorem trim : Exact s 𝜺 0 0 (-4) := s.unit.div (s.log_base.pow 4)
theorem tax : Exact s 𝜼 0 0 (-1) := s.unit.div s.log_base
theorem tip : Exact s 𝒖 0 20 0 := s.axis.pow 20
theorem core : Ruler.Range s 𝑬 0 4000 (-3) (-1) := ((tone s).pow 2).mul (s.width.pow 3)
theorem first : Ruler.Range s 𝑮 0 4000 (-1) 3 := ((tone s).pow 4).mul s.width

theorem ratio_bound : Ruler.Range s 𝒓 0 0 (-1) 0 :=
  ((s.unit.div (s.C 2)).weaken (ratio_ge s.one) (ratio_lt s.one).le s.unit)

theorem gap : Ruler.Range s (1-𝒓) 0 0 (-2) (-1) := by
  have := s.pos
  rw [ratio,show 1-y/(y+1)=1/(y+1) by field_simp;ring]
  exact s.unit.div (s.log_base.add s.unit)

end Bough
end Moat
