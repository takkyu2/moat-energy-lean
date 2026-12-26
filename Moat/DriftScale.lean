module

public import Moat.MeltResolvent

/-! # Separation of powers for a uniformly moving pair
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

structure Small (x : ℝ) : Prop where
  pos : 0 < x
  size : x ≤ 1 / 10^40
  rate : Melt.rate ≤ 1/x
  residual : residualC ≤ 1/x
  zone : MeasureTheory.volume.real LZ.zone ≤ 1/x

theorem eventually_small : ∀ᶠ x in 𝓝[>] (0:ℝ), Small x := by
  have hi : Tendsto (fun x : ℝ => x⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (by positivity : (0:ℝ) < 1/10^40)),
      hi.eventually (eventually_ge_atTop Melt.rate),
      hi.eventually (eventually_ge_atTop residualC),
      hi.eventually (eventually_ge_atTop (MeasureTheory.volume.real LZ.zone))]
    with x hx hs ht hu hv
  simp only [←one_div] at ht hu hv
  exact ⟨hx,le_of_lt hs,ht,hu,hv⟩

theorem Small.one (h : Small x) : x ≤ 1 := by linarith only [h.size]
theorem Small.mono (h : Small x) {i j : ℕ} (hij : i ≤ j := by decide) :
    x^j ≤ x^i := pow_le_pow_of_le_one h.pos.le h.one hij
theorem Small.cap (h : Small x) (i : ℕ) : x^i ≤ 1 := pow_le_one₀ h.pos.le h.one

theorem Small.drop (h : Small x) {i j : ℕ} {C : ℝ} (hij : i < j := by decide)
    (hc : 0 ≤ C := by norm_num) (hc' : C ≤ 10^40 := by norm_num) : C*x^j ≤ x^i := by
  refine (mul_le_mul_of_nonneg_left (h.mono (i := i+1) hij) hc).trans ?_
  rw [pow_succ,mul_left_comm]
  exact mul_le_of_le_one_right (pow_nonneg h.pos.le _) ((mul_le_mul hc' h.size
    h.pos.le (by positivity)).trans (by norm_num))

theorem Small.less (h : Small x) {i j : ℕ} (hij : i < j := by decide) : x^j < x^i :=
  lt_of_le_of_lt (h.mono (i := i+1) hij) (by
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos h.pos _) (by linarith only [h.size]))

theorem Small.tiny (h : Small x) (hj : x ≤ J q) : 2*x^64 ≤ LZ.tiny q := by
  rw [LZ.tiny,le_div_iff₀ areaC_pos]
  refine le_trans ?_ (pow_le_pow_left₀ h.pos.le hj 2)
  rw [mul_right_comm]
  exact h.drop (hc := by unfold areaC;norm_num) (hc' := by unfold areaC;norm_num)

end Drift
end Moat
