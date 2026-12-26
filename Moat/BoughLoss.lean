module

public import Moat.BoughWindow
public import Moat.FarSplitPay

/-! # Decay of the extra arc rows at the selected scales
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

theorem shrink : Ruler.Range s (ArcFill.fraction Z 𝑯 𝒉) 0 0 (-460) (-456) := by
  exact ((((s.C 32000).mul (s.C 4)).mul (high s)).mul (m.z.pow 2)).div (edge s)

theorem fee : Ruler.Range s (FarSplit.fee Z 𝑪 𝑯 𝒉) 0 0 (-500) (-390) := by
  have h := (m.z.add (s.C 2)).add ((s.C 2).mul ((s.C 8).mul (Bough.slope s)))
  exact (((s.C 4).mul (h.pow 2)).mul (m.shrink.mul (s.C 4))).adapt

theorem log_cost : Ruler.Range s (9+8*log (1/𝒉)) 0 0 0 5 := by
  have hp := (edge s).pos
  have hv := (edge s).le s.unit
  have hw := (s.unit.div (edge s)).le (s.unit.div s.width)
  have hl := log_le_log (by positivity) hw
  have ht := (abs_le.mp m.timing).1
  have hu : 𝒕/𝒘 ≤ 2*y := by
    rw [show 𝒕/𝒘 = (1+x)*y by have := s.xpos;have := s.pos;field_simp]
    exact mul_le_mul_of_nonneg_right (by linarith only [m.small.one]) s.pos.le
  have hb := pow_le_pow_left₀ (div_nonneg (tone s).pos.le s.width.pos.le) hu 2
  rw [div_pow] at hb
  have hm : 9+8*log (1/𝒉) ≤ 20*y^2 := by
    linarith only [ht,hb,hl,s.two,le_self_pow₀ s.one (by decide : (2:ℕ) ≠ 0),
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) s.two 2,s.large]
  exact (s.unit.weaken (by linarith only [log_nonneg ((one_le_div hp).mpr hv)])
    hm ((s.C 20).mul (s.log_base.pow 2))).adapt

theorem trace_rate : Ruler.Range s (ArcFill.loss Z (8*𝑪) 𝑯 𝝆 𝒉) 0 0 (-1000) (-300) := by
  have h := ((s.C 144).mul ((spread s).pow 2)).div ((edge s).pow 2)
  have c := (s.C 8).mul (Bough.slope s)
  have h₁ := ((s.C 24).mul h).add
    ((s.C 2).mul ((((s.C 12800).mul c).mul (high s)).div (edge s)))
  have h₂ := (s.C 16).mul (((s.C 3).mul h).add
    ((s.C 2).mul (((s.C 144).mul (c.pow 2)).mul m.log_cost)))
  exact ((s.C 8).mul (h₁.add (h₂.mul m.shrink))).adapt

end Room

end Bough
end Moat
