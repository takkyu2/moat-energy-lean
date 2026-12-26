module

public import Moat.CanopyClock

/-! # Angular budget cubed against the logarithmic thickness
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
theorem budget_bound (hn : 0 < n) (hl : 1 < ell n) (hy : 1 ≤ Y n) :
    0 ≤ Bristle.budget (A n)^3/log (1/X n) ∧
    Bristle.budget (A n)^3/log (1/X n) ≤ 32000000/√(Y n) := by
  have hY := zero_lt_one.trans_le hy
  have hs : 1 ≤ √(Y n) := Real.one_le_sqrt.mpr hy
  have hu := log_le_sub_one_of_pos (sqrt_pos.mpr hY)
  rw [log_sqrt hY.le] at hu
  have he : Bristle.budget (A n) = 1 + 10*log (Y n) := by
    simp only [Bristle.budget,A,one_div,inv_inv,log_pow]
    push_cast
    rfl
  have hb : 0 ≤ Bristle.budget (A n) := by rw [he];exact add_nonneg zero_le_one (mul_nonneg (by norm_num) (log_nonneg hy))
  have hg : Bristle.budget (A n) ≤ 21*√(Y n) := by linarith only [he,hu,hs]
  have hw : 3200*log (1/X n) = 2*ell n := by
    rw [one_div,log_inv,ell_power hn];ring
  have hp : 0 < log (1/X n) := by linarith only [hw,hl]
  have hT : Y n^2 ≤ 3200*log (1/X n) := by
    rw [hw,Y,sq_sqrt (twice_pos hl).le]
    exact (two_sided hl).2
  refine ⟨by positivity,?_⟩
  rw [div_le_div_iff₀ hp (sqrt_pos.mpr hY)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hg 3)
    (sqrt_nonneg _)).trans ?_
  have hh : (√(Y n))^4 = Y n^2 := by rw [show (4:ℕ)=2*2 by rfl,pow_mul,sq_sqrt hY.le]
  linarith only [hh,hT,hp]

theorem budget :
    Tendsto (fun n => Bristle.budget (A n)^3/log (1/X n)) 𝓵 (𝓝 0) := by
  have he := (tendsto_const_nhds (x:=(32000000:ℝ))).div_atTop
    (tendsto_sqrt_atTop.comp infinity)
  have hh := (Dilute.small.and base).mono fun _ h =>
    budget_bound h.1.1 h.1.2.2 h.2.one
  exact squeeze_zero' (hh.mono fun _ h => h.1) (hh.mono fun _ h => h.2) he

end Canopy
end Moat
