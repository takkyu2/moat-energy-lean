module

public import Moat.CanopyResult

/-! # Translate an additive lower estimate to a residual ceiling
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Acorn
open Contour Dilute
variable {p t a ξ τ ε d q K K' ρ : ℝ} {u : Repulsion}
local notation "𝑰" => Contour.phaseI
local notation "𝓵" => 𝓝[>] (0:ℝ)
local notation "𝑷" => Truncated.parameter u
set_option exponentiation.threshold 6000
set_option maxHeartbeats 1000000

theorem compare {r b : ℝ} (ht : 0 < t) (hp : 0 < 1+p/t) (hl : 1+p/t ≤ r)
    (hr : (1+b/t)*r^2 = 1) :
    b ≤ -p*(2+p/t)/(1+p/t)^2 := by
  have hh := hp.trans_le hl
  have hv : 0 < 1+b/t := pos_of_mul_pos_left (by rw [hr];exact one_pos)
    (sq_nonneg _)
  have hm : (1+b/t)*(1+p/t)^2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hl 2) hv.le).trans_eq hr
  rw [le_div_iff₀ (by positivity)]
  field_simp at hm ⊢
  linarith only [hm]

theorem ceiling_of (u : Repulsion) (h : ∀ᶠ n in 𝓵, ∀ γ : ℝ, 0 < γ → K ≤ additiveCoeff γ u n)
    {b : ℝ} (hb : -(𝑰*K)*2 < b) :
    ∀ᶠ n in 𝓵, ∀ γ : ℝ, 0 < γ → residual γ u n ≤ b := by
  let p := 𝑰*K
  have ht : Tendsto (fun n => p/twiceLog n) 𝓵 (𝓝 0) := tendsto_const_nhds.div_atTop twice_top
  have hc := ((ht.const_add 2).const_mul (-p)).div ((ht.const_add 1).pow 2) (by norm_num)
  simp only [add_zero,one_pow,div_one] at hc
  filter_upwards [Dilute.small,h,hc.eventually (ge_mem_nhds hb),
    ht.eventually (lt_mem_nhds (by norm_num : (-1:ℝ) < 0))] with n hn hn' hv hp
  intro γ hγ
  have h₀ := twice_pos hn.2.2
  refine le_trans (compare h₀ (by linarith only [hp] : 0 < 1+p/twiceLog n) ?_
    (scaled_residual hγ u hn.1 hn.2.1 hn.2.2)) hv
  rw [←ratio_coeff hγ u hn.1 hn.2.2]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hn' γ hγ) Contour.phaseI_pos.le) h₀.le)

end Acorn
end Moat
