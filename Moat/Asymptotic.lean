module

public import Moat.FiniteIntegrals
public import Moat.LogUpper
public import Moat.CubicLower

/-! # Asymptotic equivalence of the two coefficient formulations in (MK1)
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour
namespace Dilute

def ratio (γ : ℝ) (u : Repulsion) (n : ℝ) :=
  phaseI * energy γ u n / (γ * E₀ n)

def additiveCoeff (γ : ℝ) (u : Repulsion) (n : ℝ) :=
  (energy γ u n / γ - E₀ n / phaseI) / E₁ n

def constantTerm (u : Repulsion) := -LZ.B / phaseI^2 - contactD / 2 * u.inverse

theorem constant_eq (u : Repulsion) : constantTerm u = -Bstar u / (2 * phaseI) := by
  have := phaseI_pos
  unfold constantTerm Bstar
  field_simp
  ring

theorem log_ell_top : Tendsto (fun n => log (ell n)) (𝓝[>] 0) atTop :=
  tendsto_log_atTop.comp tendsto_ell

theorem twice_top : Tendsto twiceLog (𝓝[>] 0) atTop :=
  tendsto_ell.atTop_add_atTop log_ell_top

theorem log_ell_div : Tendsto (fun n => log (ell n) / ell n) (𝓝[>] 0) (𝓝 0) :=
  isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_ell

theorem small : ∀ᶠ n in 𝓝[>] (0:ℝ), 0 < n ∧ n < 1 ∧ 1 < ell n := by
  have h : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  filter_upwards [self_mem_nhdsWithin,h.eventually_lt_const zero_lt_one,
    tendsto_ell.eventually (eventually_gt_atTop 1)] with n hn hl he
  exact ⟨hn,hl,he⟩

variable {γ n : ℝ} {u : Repulsion}

theorem twice_pos (hl : 1 < ell n) : 0 < twiceLog n :=
  add_pos (zero_lt_one.trans hl) (log_pos hl)

theorem base_pos (hn : 0 < n) (hl : 1 < ell n) : 0 < E₀ n :=
  div_pos (by positivity) (sqrt_pos.mpr (twice_pos hl))

theorem scale_pos (hn : 0 < n) (hl : 1 < ell n) : 0 < diluteScale n :=
  div_pos (by positivity) (sqrt_pos.mpr (zero_lt_one.trans hl))

theorem ratio_pos (hγ : 0 < γ) (u : Repulsion) (hn : 0 < n) (hm : n < 1) (hl : 1 < ell n) :
    0 < ratio γ u n :=
  div_pos (mul_pos phaseI_pos (energy_pos hγ u hn hm)) (mul_pos hγ (base_pos hn hl))

theorem ratio_coeff (hγ : 0 < γ) (u : Repulsion) (hn : 0 < n) (hl : 1 < ell n) :
    1 + phaseI * additiveCoeff γ u n / twiceLog n = ratio γ u n := by
  have := phaseI_pos
  have := base_pos hn hl
  have := twice_pos hl
  rw [ratio,additiveCoeff,E₁]
  field_simp
  ring

theorem scaled_residual (hγ : 0 < γ) (u : Repulsion) (hn : 0 < n) (hm : n < 1)
    (hl : 1 < ell n) :
    (1 + residual γ u n / twiceLog n) * ratio γ u n ^ 2 = 1 := by
  have := phaseI_pos
  have := energy_pos hγ u hn hm
  have ht := twice_pos hl
  rw [residual,sub_sub,←twiceLog,ratio,E₀]
  field_simp
  rw [sq_sqrt ht.le]
  ring

theorem residual_identity (hγ : 0 < γ) (u : Repulsion) (hn : 0 < n) (hm : n < 1)
    (hl : 1 < ell n) :
    residual γ u n * (ratio γ u n)^2 =
      -phaseI * additiveCoeff γ u n * (ratio γ u n + 1) := by
  have ht := twice_pos hl
  have h := scaled_residual hγ u hn hm hl
  have h' := ratio_coeff hγ u hn hl
  field_simp at h h'
  linear_combination h + (ratio γ u n + 1) * h'

theorem ratio_of_mk (hγ : 0 < γ) (h : Spec.MK1 γ u) :
    Tendsto (ratio γ u) (𝓝[>] 0) (𝓝 1) := by
  have ht := (h.2.div_atTop twice_top).const_add 1
  have hl := (ht.inv₀ (by norm_num)).sqrt
  rw [add_zero,inv_one,sqrt_one] at hl
  refine hl.congr' ?_
  filter_upwards [small] with n hn
  have hr := ratio_pos hγ u hn.1 hn.2.1 hn.2.2
  rw [inv_eq_of_mul_eq_one_right (scaled_residual hγ u hn.1 hn.2.1 hn.2.2),sqrt_sq hr.le]

theorem ratio_of_additive (hγ : 0 < γ) (h : Spec.Additive γ u) :
    Tendsto (ratio γ u) (𝓝[>] 0) (𝓝 1) := by
  change Tendsto (additiveCoeff γ u) _ (𝓝 (constantTerm u)) at h
  have ht := ((h.const_mul phaseI).div_atTop twice_top).const_add 1
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [small] with n hn
  exact ratio_coeff hγ u hn.1 hn.2.2

theorem additive_of_mk (hγ : 0 < γ) (h : Spec.MK1 γ u) : Spec.Additive γ u := by
  have hr := ratio_of_mk hγ h
  have hi := phaseI_pos
  have ht := ((h.2.mul (hr.pow 2)).neg).div
    ((hr.add_const 1).const_mul phaseI) (by positivity)
  change Tendsto (additiveCoeff γ u) _ (𝓝 (constantTerm u))
  rw [constant_eq,show 2 * phaseI = phaseI * (1+1) by ring]
  rw [one_pow,mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [small] with n hn
  have hp := ratio_pos hγ u hn.1 hn.2.1 hn.2.2
  simp only [Pi.div_apply]
  rw [residual_identity hγ u hn.1 hn.2.1 hn.2.2]
  field_simp

theorem mk_of_additive (hγ : 0 < γ) (h : Spec.Additive γ u) : Spec.MK1 γ u := by
  refine ⟨small.mono fun n hn => energy_pos hγ u hn.1 hn.2.1,?_⟩
  have hr := ratio_of_additive hγ h
  have hi := phaseI_pos
  change Tendsto (additiveCoeff γ u) _ (𝓝 (constantTerm u)) at h
  have ht := ((h.const_mul (-phaseI)).mul (hr.add_const 1)).div (hr.pow 2) (by norm_num)
  rw [constant_eq,show -phaseI * (-Bstar u / (2*phaseI)) * (1+1) / (1:ℝ)^2 = Bstar u
    by field_simp; ring] at ht
  refine ht.congr' ?_
  filter_upwards [small] with n hn
  have hp := ratio_pos hγ u hn.1 hn.2.1 hn.2.2
  simp only [Pi.div_apply]
  rw [div_eq_iff (by positivity)]
  exact (residual_identity hγ u hn.1 hn.2.1 hn.2.2).symm

theorem mk_iff_additive (hγ : 0 < γ) (u : Repulsion) : Spec.MK1 γ u ↔ Spec.Additive γ u :=
  ⟨additive_of_mk hγ,mk_of_additive hγ⟩

end Dilute
end Moat
