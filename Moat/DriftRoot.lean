module

public import Moat.DriftNewton

/-! # A nearby exact contour pair without selecting a branch of an inverse function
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

def basin (p q : Momentum) (r : ℝ) := {u : Momentum | ‖u‖ + 2 * (miss p q u / J q) ≤ r}

theorem basin_compact (p : Momentum) (hj : 0 < J q) (r : ℝ) :
    IsCompact (basin p q r) := by
  have hc : Continuous (fun u => ‖u‖ + 2 * (miss p q u / J q)) :=
    continuous_norm.add (continuous_const.mul ((miss_continuous p q).div_const _))
  refine (isCompact_closedBall (0 : Momentum) r).of_isClosed_subset
    (isClosed_le hc continuous_const) ?_
  intro u hu
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (le_add_of_nonneg_right (mul_nonneg zero_le_two
    (div_nonneg (miss_nonneg p q u) hj.le))).trans hu

theorem basin_start (hq : q ∈ curve) (hj : 0 < J q) (hp : 4*‖q-p‖ ≤ r * J q) :
    (0 : Momentum) ∈ basin p q r := by
  have h : g (-q) = 0 := center_zero hq true
  have h' : g Q = 0 := center_zero hq false
  have he := g_lipschitz (-q+(q-p)) (-q)
  rw [h,sub_zero,add_sub_cancel_left] at he
  simp only [basin,Set.mem_ofPred_eq,norm_zero,zero_add,miss,add_zero,h',abs_zero,sub_zero]
  rw [←mul_div_assoc,div_le_iff₀ hj]
  linarith

theorem basin_step (hj : 0 < J q) (hp : 4*‖q-p‖ ≤ r * J q)
    (hr : 32*r ≤ J q) {u : Momentum} (hu : u ∈ basin p q r) :
    u + step p q u ∈ basin p q r ∧ miss p q (u+step p q u) ≤ miss p q u / 2 := by
  change ‖u‖ + 2 * (miss p q u / J q) ≤ r at hu
  have h₀ := div_nonneg (miss_nonneg p q u) hj.le
  have h₁ := step_size p hj u
  have hr' : 0 ≤ r := by linarith [norm_nonneg u]
  have h₂ : ‖q-p-u‖ ≤ 2*r :=
    (norm_sub_le _ _).trans (by nlinarith [J_le q,norm_nonneg (q-p)])
  have h₃ : 2 * (2*‖step p q u‖ + ‖u‖ + ‖q-p-u‖) ≤ J q / 2 := by linarith
  have he : miss p q (u+step p q u) ≤ miss p q u / 2 :=
    (improve p hj u).trans ((mul_le_mul h₃ h₁ (norm_nonneg _) (by positivity)).trans_eq
      (by field_simp))
  refine ⟨?_,he⟩
  change ‖u+step p q u‖ + 2 * (miss p q (u+step p q u) / J q) ≤ r
  have hk := div_le_div_of_nonneg_right he hj.le
  rw [div_right_comm] at hk
  linarith [norm_add_le u (step p q u)]

theorem solve (hq : q ∈ curve) (hj : 0 < J q)
    (hp : 4*‖q-p‖ ≤ r * J q) (hr : 32*r ≤ J q) :
    ∃ u v : Momentum, u+v = q-p ∧ ‖u‖ ≤ r ∧ ‖v‖ ≤ 2*r ∧ g (Q+u) = 0 ∧ g (-q+v) = 0 := by
  obtain ⟨u,hu,hmin⟩ := (basin_compact p hj r).exists_isMinOn
    ⟨0,basin_start hq hj hp⟩ (miss_continuous p q).continuousOn
  obtain ⟨hm,he⟩ := basin_step hj hp hr hu
  have hh : miss p q u ≤ miss p q (u+step p q u) := hmin hm
  have hh' : miss p q u = 0 := by linarith [miss_nonneg p q u]
  change ‖u‖ + 2 * (miss p q u / J q) ≤ r at hu
  simp only [hh',zero_div,mul_zero,add_zero] at hu
  have hv : ‖q-p-u‖ ≤ 2*r :=
    (norm_sub_le _ _).trans (by nlinarith [J_le q,norm_nonneg u])
  refine ⟨u,q-p-u,by abel,hu,hv,?_⟩
  rw [miss,add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _),
    abs_eq_zero,abs_eq_zero] at hh'
  exact hh'

end Drift
end Moat
