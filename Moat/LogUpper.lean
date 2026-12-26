module

public import Moat.Dyadic
public import Moat.DiluteSpec
public import Moat.PowerUpper

/-! # An upper bound of order n^(5/2)/√log(1/n) for the canonical energy
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace HC.Tune

theorem scale_pos (q : ℕ) : 0 < scale q := by unfold scale; positivity

theorem scale_log (q : ℕ) : log (scale q) = -64 * q * log 2 := by
  simp only [scale,log_pow,log_inv,Nat.cast_ofNat]
  ring

theorem scale_den_log (q r : ℕ) :
    log ((scale q / 2^r)^2) = -(128 * (q:ℝ) + 2*r) * log 2 := by
  rw [log_pow,log_div (scale_pos q).ne' (by positivity),scale_log,log_pow]
  push_cast
  ring

theorem choose_density {n : ℝ} (hn : 0 < n) (hl : 3000 ≤ log (1/n)) :
    ∃ q : ℕ, 16 ≤ q ∧ n ≤ (scale q / 2)^2 ∧
      √(log (1/n)) ≤ 20*√q := by
  let y := (log (1/n)/log 2 - 2) / 128
  let q := ⌊y⌋₊
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h2' : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hy : 16 ≤ y := by
    unfold y
    have : 3000 ≤ log (1/n)/log 2 := (le_div_iff₀ h2).mpr (by linarith)
    linarith
  have hq : 16 ≤ q := Nat.le_floor (by simpa using hy)
  have hq' : 16 ≤ (q:ℝ) := by exact_mod_cast hq
  have hq₀ : (q : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hq₁ : y < q + (1:ℝ) := Nat.lt_floor_add_one y
  unfold y at hq₀ hq₁
  have ha : (128*q+2)*log 2 ≤ log (1/n) := (le_div_iff₀ h2).mp (by linarith)
  have hb : log (1/n) ≤ (128*q+130)*log 2 := (div_le_iff₀ h2).mp (by linarith)
  have he : log (1/n) = - log n := by rw [one_div,log_inv]
  have hsq := scale_pos q
  refine ⟨q,hq,?_,?_⟩
  · apply (log_le_log_iff hn (by positivity)).mp
    have hg := scale_den_log q 1
    rw [pow_one,Nat.cast_one] at hg
    linarith
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by linarith : 0 ≤ log (1/n)),sq_sqrt (by positivity)]
    nlinarith

theorem log_upper (u : Repulsion) {n : ℝ} (hn : 0 < n) (hn' : n < 1)
    (hl : 3000 ≤ log (1/n)) :
    reduced u n ≤ 256000000000 * n^(5/2 : ℝ) / √(log (1/n)) := by
  obtain ⟨q,hq,hnt,hs⟩ := choose_density hn hl
  have hqp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hp : 0 < log (1/n) := by linarith
  let t := 2*√n
  let x := t ^ ((↑(64:ℕ) : ℝ)⁻¹)
  have ht : 0 < t := by unfold t; positivity
  have hx : 0 < x := rpow_pos_of_pos ht _
  have he : x^64 = t := rpow_inv_natCast_pow ht.le (by decide)
  have hnq : n = (x^64/2)^2 := by
    rw [he,show t/2=√n by unfold t; ring,sq_sqrt hn.le]
  have hw : x ≤ ((2:ℝ)^q)⁻¹ := by
    apply (pow_le_pow_iff_left₀ hx.le (by positivity) (by decide : 64 ≠ 0)).mp
    have hle := le_of_sq_le_sq (hnq.symm.trans_le hnt)
      (div_nonneg (scale_pos _).le (by norm_num))
    exact (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2)).mp hle
  refine (height_upper u hn hn' hq hx hw hnq.le).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),he]
  refine (mul_le_mul_of_nonneg_left hs (by positivity :
      0 ≤ 400000000 * t^5)).trans_eq ?_
  rw [five_halves hn]
  conv => rhs; arg 1; arg 2; arg 1; rw [←sq_sqrt hn.le]
  unfold t
  ring

end HC.Tune
theorem tendsto_ell : Tendsto ell (𝓝[>] 0) atTop := by
  unfold ell
  simpa only [one_div,Function.comp_def] using
    tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))

theorem uniform_log_upper {n γ : ℝ} (hγ : 0 < γ) (u : Repulsion)
    (hn : 0 < n) (hn' : n < 1) (hl : 3000 ≤ ell n) :
    energy γ u n ≤ 256000000000 * γ * diluteScale n := by
  refine (mul_le_mul_of_nonneg_left (HC.Tune.log_upper u hn hn' hl) hγ.le).trans_eq ?_
  unfold diluteScale ell
  ring

theorem upper_order : Spec.UpperOrder := by
  refine ⟨256000000000,by norm_num,?_⟩
  have hn : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  filter_upwards [self_mem_nhdsWithin,hn.eventually_lt_const zero_lt_one,
    tendsto_ell.eventually (eventually_ge_atTop 3000)] with n h h' hl
  exact fun _ hγ u => uniform_log_upper hγ u h h' hl

end Moat
