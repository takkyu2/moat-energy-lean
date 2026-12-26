module

public import Moat.DriftRow

/-! # Lower control on the variable mass and its Lipschitz constant
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tiles

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ
open LZ.Mid
variable {x a b r t : ℝ} {p q k : Momentum}
set_option exponentiation.threshold 5000
open Drift
variable {z : Momentum → ℝ} {w : ℝ}

def Slow (x : ℝ) (z : Momentum → ℝ) :=
  ∀ k l, |z k - z l| ≤ 32*x^1590 * ‖k-l‖

theorem fixed_slow (h : Small x) : Slow x 0 := by
  have := h.pos
  intro k l
  simp only [Pi.zero_apply,sub_self,abs_zero]
  positivity

theorem angular_slow (p q : Momentum) (hw : w^2 ≤ x^1590) : Slow x (shiftCost p q w) := by
  intro k l
  rw [shiftCost,shiftCost,←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
  have he := cost_lip (Q-p-k) (Q-p-l)
  rw [show Q-p-k-(Q-p-l) = l-k by abel,norm_sub_rev] at he
  have hh := cost_lip k l
  have hu : |cost p + cost k + cost (Q-p-k) - 2*cost q -
      (cost p + cost l + cost (Q-p-l) - 2*cost q)| ≤ 32*‖k-l‖ := by
    simp only [abs_le] at he hh ⊢
    constructor <;> linarith
  exact (mul_le_mul hw hu (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem lower (h : Params x p q) (hz : Change x a q z)
    (hk : k ∈ zone) : (radius p k)^2+a^2 ≤ 2 * Drift.denom p a z k := by
  have hx := h.pos
  have he : Drift.denom p a z k = (radius p k)^2+a^2+z k := by simp only [Drift.denom,radius_sq,h₂]
  by_cases hh : radius q k ≤ 2*x^64
  · obtain ⟨d,hd⟩ := near_center h.toSmall h.mem h.lower hk hh
    have hn := (abs_le.mp (hz.2.2 d k (hd.trans
      (le_trans (h.mono (i := 50) (by decide)) (by linarith [pow_nonneg hx.le 50]))))).1
    have hh' : 2*x^24 ≤ 1 := by simpa using h.drop (C := 2) (i := 0) (j := 24)
    nlinarith [sq_nonneg (radius p k),mul_le_mul_of_nonneg_right hh' (sq_nonneg a)]
  · have hm := far h hz (lt_of_not_ge hh)
    have hu := (abs_le.mp (hz.2.1 k)).1
    linarith [h.mono (i := 128) (j := 320)]

end Tiles
end Moat
