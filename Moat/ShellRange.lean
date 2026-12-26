module

public import Moat.ShellLog
public import Moat.ScatterPair

/-! # A shell uses its full logarithmic width up to a summable error
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Scatter.Range

open Atlas
variable {B : ℕ} [NeZero B] {r K δ C ε U h D P L : ℝ} {p : Site B}
    (s : Range B r K δ C ε U h D)
include s

theorem total_inner (hr' : 1/2 ≤ r) (hK : r*π ≤ ∫ t in Atlas.cut K, profile t)
    (hp : Low δ U p) {L : ℝ} (hL : r*L ≤ 2*log (r^2*D/h)) :
    r^4 * L * volume B ≤ 4*π*jac p * total C U h D p := by
  have hr := s.rho
  have hb : (0:ℝ) < B := by exact_mod_cast NeZero.pos B
  have hl := Atlas.interior hr' s.small s.mesh s.span s.Dsmall
  have h₁ : r^2*L ≤ step B * ∑ i : ZMod B, reciprocal h D i :=
    le_trans (by linarith only [mul_le_mul_of_nonneg_left hL hr.le]) hl
  have h₂ := mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) (fun i _ => s.fiber hK hp i)) (step_pos B).le
  simp only [←mul_sum,←total_eq] at h₂
  have hx : r^4 * L * π ≤ step B * (jac p * (step B * total C U h D p)) := by
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ r^2*π)]) h₂
  rw [step] at hx
  have hv := mul_le_mul_of_nonneg_right hx (sq_nonneg (B:ℝ))
  rw [volume]
  apply le_of_mul_le_mul_left _ pi_pos
  convert hv using 1
  · ring
  · field_simp;ring

theorem enough_inner (hr' : 1/2 ≤ r) (hK : r*π ≤ ∫ t in Atlas.cut K, profile t) (hp : Low δ U p)
    {L : ℝ} (hL : r*L ≤ 2*log (r^2*D/h)) (hl : 4*π ≤ r^4*L) :
    volume B ≤ total C U h D p := by
  have hj := s.axis.trans_le hp.1
  apply le_of_mul_le_mul_left _ (show 0 < 4*π*jac p by positivity)
  exact (mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (by positivity) (jac_le p)).trans hl) (volume_pos B).le).trans
    (s.total_inner hr' hK hp hL)

theorem rate_inner (hr' : 1/2 ≤ r) (hK : r*π ≤ ∫ t in Atlas.cut K, profile t) (hp : Low δ U p)
    {L : ℝ} (hL : r*L ≤ 2*log (r^2*D/h)) (hl : 4*π ≤ r^4*L) :
    Weave.rate (Duet.tip B) p (prob C U h D) ≤ 4*π*jac p / (r^4*L) := by
  have he := (volume_pos B).trans_le (s.enough_inner hr' hK hp hL hl)
  rw [rate_eq he,div_le_div_iff₀ he ((by positivity : 0 < 4*π).trans_le hl),mul_comm (volume B)]
  exact s.total_inner hr' hK hp hL


omit s [NeZero B] in
theorem log_width (hr : 1/2 ≤ r) (hr' : r < 1) (hP : 0 < P)
    (hL : 12 ≤ 2*log P) (hh : 0 < h) (he : D = P*(r*h)) :
    r*(2*log P) ≤ 2*log (r^2*D/h) := by
  have hp : 0 < r := by linarith
  have hl : -log r ≤ 2*(1-r) := by
    have h₁ := log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [log_inv] at h₁
    exact h₁.trans (by rw [sub_le_iff_le_add,← one_div, div_le_iff₀ hp]; nlinarith)
  rw [he,show r^2*(P*(r*h))/h = P*r^3 by field_simp,log_mul hP.ne' (by positivity),log_pow]
  push_cast
  linarith only [hl,mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hr'.le)]

end Scatter.Range
end Moat
