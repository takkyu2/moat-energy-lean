module

public import Moat.DriftDenom

/-! # Control the sum of angular masses near either translated intersection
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

variable {w : ℝ}

theorem cost_lip (p q : Momentum) : |cost p - cost q| ≤ 16 * ‖p-q‖ := by
  rw [cost,cost,←mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 4*π)]
  exact mul_le_mul (by linarith [pi_lt_four])
    ((abs_abs_sub_abs_le _ _).trans ((abs_sin_sub_sin_le _ _).trans (dy_le (p-q))))
    (abs_nonneg _) (by norm_num)

theorem cost_sum (q : Momentum) (d : Bool) :
    cost (center q d) + cost (center q (!d)) = cost q := by
  cases d <;> simp [center,Q,cost,J]

def shiftCost (p q : Momentum) (w : ℝ) (k : Momentum) :=
  w^2 * (cost p + cost k + cost (Q-p-k) - 2*cost q)

theorem cost_local {d : Bool} (h : Params x p q) (hk : ‖k-center q d‖ ≤ 2*x^50) :
    |cost p + cost k + cost (Q-p-k) - 2*cost q| ≤ x^49 := by
  have h₀ := cost_lip p q
  rw [norm_sub_rev] at h₀
  have h₁ := cost_lip k (center q d)
  have h₂ := cost_lip (Q-p-k) (center q (!d))
  rw [show Q-p-k-center q (!d) = q-p-(k-center q d) by rw [←center_other];abel] at h₂
  rw [abs_le] at h₀ h₁ h₂ ⊢
  have hp := h.move.trans (h.mono (i := 50) (by decide))
  have ht := norm_sub_le (q-p) (k-center q d)
  have hc := h.drop (C := 96) (i := 49) (j := 50)
  constructor <;> linarith only [cost_sum q d,h₀,h₁,h₂,hp,hk,ht,hc]

theorem shift_change (h : Params x p q) (ha : x^805 ≤ a) (hw : w^2 ≤ x^1590) :
    Change x a q (shiftCost p q w) := by
  have hx := h.pos
  refine ⟨?_,fun k => ?_,fun i k hk => ?_⟩
  · unfold shiftCost cost J
    fun_prop
  · have hc (q : Momentum) : 0 ≤ cost q := by unfold cost J; positivity
    have hu : |cost p + cost k + cost (Q-p-k) - 2*cost q| ≤ 80 := by
      rw [abs_le]
      constructor <;> linarith [hc q,hc p,hc k,hc (Q-p-k),cost_le q,cost_le p,
        cost_le k,cost_le (Q-p-k)]
    rw [shiftCost,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm]
    exact (mul_le_mul hu hw (sq_nonneg _) (by norm_num)).trans (h.drop (by decide))
  · rw [shiftCost,abs_mul,abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul hw (cost_local h hk) (abs_nonneg _) (by positivity)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (pow_nonneg hx.le _) ha 2) (pow_nonneg hx.le 24))
    rw [←pow_mul,←pow_add,←pow_add]
    exact h.mono (by decide)

end Drift
end Moat
