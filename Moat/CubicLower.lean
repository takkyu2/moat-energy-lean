module

public import Moat.Response
public import Moat.Thermo

/-! # A positive cubic lower bound for every many-body state
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace


/-- The trial argument never uses a sign of a hopping matrix element. -/
theorem optimize_tube {n V P T : ℝ} (hn : 0 < n) (hn' : n ≤ 1) (hv : 0 < V)
    (hp : 0 ≤ P) (ht : 0 ≤ T)
    (he : n * V ≤ 8 * (n/32) * V + T / (n/32)^2 +
      √(V * P) + 80 * √(V * T / (n/32))) :
    n^3 * V ≤ 823296 * T + 4 * P := by
  have hY (b z : ℝ) (hz : 0 ≤ z) :
      n^2 * (b * √z) ≤ n^3 * V / 4 + b^2 * (n * z / V) := by
    have h₁ := sq_nonneg (n * V / 2 - b * √z)
    have h₂ : (n * V / 2)^2 + b^2*z ≥ n * V * (b * √z) := by
      rw [sub_sq, mul_pow b, sq_sqrt hz] at h₁
      linarith only [h₁]
    field_simp
    linarith only [h₂]
  have h₁ := hY 1 (V*P) (by positivity)
  have h₂ := hY 80 (V*T/(n/32)) (by positivity)
  rw [show n * (V * P) / V = n * P by field_simp] at h₁
  rw [show n * (V * T / (n / 32)) / V = 32 * T by field_simp] at h₂
  have h₃ := mul_le_mul_of_nonneg_left he (sq_nonneg n)
  simp only [mul_add] at h₃
  rw [show n^2 * (T / (n/32)^2) = 1024 * T by field_simp; ring] at h₃
  linarith only [h₁,h₂,h₃,mul_le_of_le_one_left hp hn']

def cubicCost (u : Repulsion) := 823296 + 8 * u.inverse

theorem cubicCost_pos (u : Repulsion) : 0 < cubicCost u := by
  have := u.strength_nonneg
  unfold cubicCost Repulsion.inverse
  positivity

variable {L : ℕ} [NeZero L] {u : Repulsion} {N : ℕ} {ψ : Wave (Site L)}

theorem density_mul_volume (L N : ℕ) [NeZero L] : density L N * volume L = N :=
  div_mul_cancel₀ _ (volume_pos L).ne'

theorem cubic_form (h : State u N ψ) (hn : 0 < density L N) (hn' : density L N ≤ 1)
    (hL : 32 ≤ density L N * L) :
    density L N ^ 3 * volume L ≤ cubicCost u * form u ψ := by
  have he := density_mul_volume L N
  have ht := tube_estimate h (by positivity : 0 < density L N / 32)
    (by linarith) (by linarith only [he])
  have hc := optimize_tube hn hn' (volume_pos L) (pairs_nonneg ψ) (kinetic_nonneg ψ)
    (he.le.trans ht)
  refine hc.trans ?_
  cases u with
  | hard => simp [h.fits.no_pairs, cubicCost, Repulsion.inverse, form, Repulsion.strength]
  | finite a ha =>
    have h₁ := kinetic_nonneg ψ
    have h₂ := pairs_nonneg ψ
    simp only [cubicCost,Repulsion.inverse,Repulsion.strength,form]
    field_simp
    nlinarith only [h₁,mul_nonneg (sq_nonneg a) h₂]

theorem cubic_box (u : Repulsion) (N : ℕ) (hn : 0 < density L N)
    (hn' : density L N ≤ 1) (hL : 32 ≤ density L N * L) :
    density L N ^ 3 / cubicCost u ≤ box u L N := by
  obtain ⟨ψ,h,hg⟩ := exists_ground u L N (fun _ => particles_le hn')
  rw [box_val,hg,div_le_div_iff₀ (cubicCost_pos _) (volume_pos _),mul_comm (form u ψ)]
  exact cubic_form h hn hn' hL

theorem cubic_lower (u : Repulsion) {n : ℝ} (hn : 0 < n) (hn' : n < 1) :
    n ^ 3 / cubicCost u ≤ reduced u n := by
  have ht := floor_ratio hn
  refine le_of_tendsto_of_tendsto ((ht.pow 3).div_const (cubicCost u))
    (reduced_bulk u hn hn' id _ tendsto_id ht) ?_
  have hc : Tendsto (fun L : ℕ => (n/2) * (L : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [eventually_gt_atTop (0 : ℕ), ht.eventually_const_lt (show n / 2 < n by linarith),
    ht.eventually_lt_const hn', hc.eventually (eventually_ge_atTop 32)] with L hl hpos hneg hL
  have : NeZero L := ⟨hl.ne'⟩
  exact cubic_box u _ (lt_trans (by positivity) hpos) hneg.le
    (hL.trans (mul_le_mul_of_nonneg_right hpos.le (Nat.cast_nonneg L)))

theorem energy_pos {γ n : ℝ} (hγ : 0 < γ) (u : Repulsion) (hn : 0 < n) (hn' : n < 1) :
    0 < energy γ u n := by
  exact mul_pos hγ (lt_of_lt_of_le (div_pos (by positivity) (cubicCost_pos _))
    (cubic_lower u hn hn'))

end Moat
