module

public import Moat.CanopyPenalty

/-! # Removing the reserve of particles at the additive scale
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Canopy
open Contour Dilute Ruler
variable {x y v n β Z C M ε : ℝ} {d : Momentum → ℝ} {u : Repulsion}
local notation "𝑰" => Contour.phaseI
local notation "𝓵" => 𝓝[>] (0:ℝ)
set_option exponentiation.threshold 5000
set_option maxHeartbeats 800000
def correction (k n : ℝ) :=
  (2+X n)*((1+X n)^2+1)*(X n*Y n^2)/𝑰 + k*(1+X n)^2

theorem aim_eq (k : ℝ) (hn : 0 < n) (hl : 1 < ell n) :
    aim k n = E₀ n/𝑰 + correction k n*E₁ n := by
  have hx := positive n
  have hy : 0 < Y n := sqrt_pos.mpr (twice_pos hl)
  have hi := phaseI_pos
  have ht : Y n^2 = twiceLog n := sq_sqrt (twice_pos hl).le
  have hh : E₀ n = (X n^1600)^2 * W n := by
    have h := scale_id hx hy (show Y n^2 = twiceLog (X n^1600) by rw [root hn,ht])
    exact (congrArg E₀ (root hn).symm).trans h
  rw [E₁,hh,←ht,aim,correction,S,W]
  field_simp
  ring

theorem reserve (k : ℝ) : Tendsto (correction k) 𝓵 (𝓝 k) := by
  have h₀ : Tendsto (fun n => X n*Y n^2) 𝓵 (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (positive n).le (sq_nonneg _))
      (base.mono fun _ s => (s.axis.mul (s.log_base.pow 2)).le (Bough.tax s)) vanish
  have h := (zero.const_add 1).pow 2
  have hh := ((((zero.const_add 2).mul (h.add_const 1)).mul h₀).div_const 𝑰).add (h.const_mul k)
  simpa only [mul_zero,zero_div,zero_add,add_zero,one_pow,mul_one] using! hh

end Canopy
end Moat
