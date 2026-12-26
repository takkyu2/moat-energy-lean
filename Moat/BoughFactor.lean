module

public import Moat.BoughWidth

/-! # Keeping the kinetic coefficient on every regular leg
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
def factor (x y : ℝ) := (1+1/y)*(1+x)^2*(1+8*(1/y^4)^2)/(ratio y)^4
variable (s)
include s
theorem rate : factor x y ≤ 1+2560/y := by
  have hy := s.pos
  have hx := s.xpos
  have ha : 1+x ≤ 1+1/y := add_le_add le_rfl (s.axis.le (tax s))
  have hb : 1+8*(1/y^4)^2 ≤ 1+1/y :=
    add_le_add le_rfl (((s.C 8).mul ((trim s).pow 2)).le (tax s))
  have hc : factor x y ≤ (1+1/y)^8 := by
    rw [factor]
    refine (div_le_div_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha 2) (by positivity))
      hb (by positivity) (by positivity)) (by positivity : 0 ≤ 𝒓^4)).trans_eq ?_
    rw [ratio]
    field_simp
  have h : 1+1/y ≤ 2 := by linarith only [(tax s).le s.unit]
  have h' : 0 ≤ 1+1/y := by positivity
  have hh : ∀ n : ℕ, (1+1/y)^n ≤ 1+((2:ℝ)^n-1)/y := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      have hu := div_le_div_of_nonneg_right (pow_le_pow_left₀ h' h n) hy.le
      rw [pow_succ,pow_succ]
      exact (show _ = (1+1/y)^n + (1+1/y)^n/y by ring).le.trans
        ((add_le_add ih hu).trans_eq (by ring))
  exact hc.trans ((hh 8).trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (by norm_num) hy.le)))

end Bough
end Moat
