module

public import Moat.LogPowerTransfer
public import Moat.OctaveSum
public import Moat.Asymptotic

/-! # An unconditional exponent for both thermodynamic ground energies
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace


set_option exponentiation.threshold 2000

theorem log_power_five : Spec.LogPower (10^930) 5 := by
  apply BoxTransfer.log_both (k:=2) (by positivity) (by positivity : 0 < (1:ℝ)/10^400)
  intro L _ N ψ x hψ hx hx' hn hl
  rw [Real.rpow_ofNat]
  rw [←pow_mul] at hl
  exact Octave.finite hψ ⟨hx,hx'⟩ hn hl

theorem log_scale_limit {c : ℝ} (hc : 0 < c) (p : ℝ) :
    Tendsto (fun n => log (c * (n^(5/2:ℝ) / ell n^p)) / log n)
      (𝓝[>] 0) (𝓝 (5/2)) := by
  have ha : Tendsto (fun n => log c / ell n) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_ell
  have hb := ((tendsto_const_nhds (x:=(5/2:ℝ))).sub ha).add (Dilute.log_ell_div.const_mul p)
  rw [mul_zero,sub_zero,add_zero] at hb
  refine hb.congr' ?_
  filter_upwards [Dilute.small] with n hn
  have hn' := hn.1
  have hl : 0 < ell n := lt_trans zero_lt_one hn.2.2
  rw [log_mul hc.ne' (by positivity),log_div (by positivity) (by positivity),
    log_rpow hn', log_rpow hl,show log n = -ell n by rw [ell,one_div,log_inv,neg_neg]]
  field_simp
  ring

theorem Spec.LogPower.exponent {C p : ℝ} (h : Spec.LogPower C p) (hc : 0 < C) :
    Spec.EnergyExponent := by
  intro γ hγ u
  have hi : 0 ≤ u.inverse := inv_nonneg.mpr u.strength_nonneg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (log_scale_limit (show 0 < 256000000000*γ by positivity) (1/2))
    (log_scale_limit (show 0 < γ/C/(1+54*u.inverse) by positivity) p) ?_ ?_
  · filter_upwards [h,Dilute.small] with n hb hn
    have hn' := hn.1
    have h₀ := log_neg hn' hn.2.1
    rw [div_eq_mul_inv _ (log n),div_eq_mul_inv _ (log n)]
    apply mul_le_mul_of_nonpos_right _ (inv_nonpos.mpr h₀.le)
    rw [←sqrt_eq_rpow]
    exact log_le_log (energy_pos hγ u hn' hn.2.1) (hb γ hγ u).2
  filter_upwards [h,Dilute.small] with n hb hn
  have hn' := hn.1
  have hl : 0 < ell n := lt_trans zero_lt_one hn.2.2
  have h₀ := log_neg hn' hn.2.1
  rw [div_eq_mul_inv _ (log n),div_eq_mul_inv _ (log n)]
  apply mul_le_mul_of_nonpos_right _ (inv_nonpos.mpr h₀.le)
  apply log_le_log (by positivity)
  exact le_trans (le_of_eq (by ring)) (hb γ hγ u).1

theorem energy_exponent : Spec.EnergyExponent := log_power_five.exponent (by positivity)

end Moat
