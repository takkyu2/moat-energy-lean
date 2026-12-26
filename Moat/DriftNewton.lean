module

public import Moat.DriftSlope

/-! # One frozen-Jacobian correction for both legs simultaneously
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Drift

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ
open LZ.Mid
variable {x a b r t : ℝ} {p q k : Momentum}
set_option exponentiation.threshold 5000

def miss (p q u : Momentum) := |g (Q+u)| + |g (-q+(q-p-u))|
def adjust (q : Momentum) (a b : ℝ) : Momentum :=
  (a,(b - sin q.1*a)/sin q.2)

def step (p q u : Momentum) := adjust q (g (Q+u)) (g (-q+(q-p-u)))

theorem miss_nonneg (p q u : Momentum) : 0 ≤ miss p q u := by unfold miss; positivity
theorem miss_continuous (p q : Momentum) : Continuous (miss p q) := by
  unfold miss g
  fun_prop

theorem step_size (p : Momentum) (hj : 0 < J q) (u : Momentum) :
    ‖step p q u‖ ≤ miss p q u / J q := by
  unfold step adjust miss
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  refine max_le ?_ ?_
  · exact (le_add_of_nonneg_right (abs_nonneg _)).trans
      (le_div_self (by positivity) hj (J_le q))
  rw [abs_div]
  apply div_le_div_of_nonneg_right _ hj.le
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,add_comm]
  exact add_le_add_left (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)) _

theorem adjust_left (q : Momentum) (a b : ℝ) :
    linear Q (adjust q a b) = -a := by simp [linear,Q,adjust]

theorem adjust_right (hj : 0 < J q) (a b : ℝ) : linear (-q) (-(adjust q a b)) = -b := by
  have hn : sin q.2 ≠ 0 := abs_pos.mp hj
  simp only [linear,adjust,Prod.fst_neg,Prod.snd_neg,sin_neg]
  field_simp
  ring

theorem improve (p : Momentum) (hj : 0 < J q) (u : Momentum) :
    miss p q (u + step p q u) ≤
      2 * (2*‖step p q u‖ + ‖u‖ + ‖q-p-u‖) * ‖step p q u‖ := by
  have h₀ := g_mixed Q u (step p q u)
  have h₁ := g_mixed (-q) (q-p-u) (-step p q u)
  have hl : linear Q (step p q u) = -g (Q+u) := adjust_left ..
  have hr : linear (-q) (-step p q u) = -g (-q+(q-p-u)) := adjust_right hj _ _
  rw [hl,sub_neg_eq_add,sub_add_cancel] at h₀
  rw [hr,sub_neg_eq_add,sub_add_cancel,norm_neg] at h₁
  rw [miss,←add_assoc,show -q+(q-p-(u+step p q u)) = -q+(q-p-u)+ -step p q u by abel]
  exact (add_le_add h₀ h₁).trans_eq (by ring)

end Drift
end Moat
