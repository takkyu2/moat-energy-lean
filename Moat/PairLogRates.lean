module

public import Moat.PairLogMeter

/-! # The leading logarithm and the angular and spectator losses
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace PairLog

open Moat.Atlas Moat.Chords Moat.Shear
variable {L : ℕ} [NeZero L] {k l q P : Site L}
  {r t w u a b e δ s₀ T B D A d α η : ℝ}
local notation "𝑉" => volume L


def loss (r w δ : ℝ) := 1+log (1/r)+log (max w δ/δ)

theorem short (hw : 0 < w) (hw' : w ≤ 1) (hδ : 0 < δ) (he : 0 ≤ e) (he' : e ≤ 1)
    (he₀ : e*log (1/w) ≤ 1) :
    factor e * log (11/δ) ≤ log (1/w) + 15000*(1+log (max w δ/δ)) := by
  have h₁ := log_nonneg ((one_le_div hδ).mpr (le_max_right w δ))
  have h₂ := log_nonneg ((one_le_div hw).mpr hw')
  have hf : factor e ≤ 1+1200*e := by
    unfold factor
    have hh := pow_le_of_le_one he he' (by decide : 2 ≠ 0)
    have hb := pow_le_of_le_one he he' (by decide : 3 ≠ 0)
    linarith only [hh,hb,he]
  have hf' : factor e ≤ 1201 := by linarith only [he',hf]
  have hg : 0 ≤ factor e := by unfold factor;positivity
  have h₃ : log (11/δ) ≤ log (1/w)+(10+log (max w δ/δ)) := by
    rw [log_div (by norm_num) hδ.ne',log_div one_ne_zero hw.ne',log_one,
      log_div (hw.trans_le (le_max_left ..)).ne' hδ.ne']
    linarith only [log_le_log hw (le_max_left w δ),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<11)]
  have h₄ := mul_le_mul_of_nonneg_right hf h₂
  have h₅ := mul_le_mul_of_nonneg_right hf' (by positivity : 0 ≤ 10+log (max w δ/δ))
  linarith only [mul_le_mul_of_nonneg_left h₃ hg,h₄,h₅,he₀,h₁]

theorem fees (hr : 0 < r) (hr' : r ≤ 1) (hw : 0 < w) (hw' : w ≤ 1)
    (hδ : 0 < δ) (he : 0 ≤ e) (he' : e ≤ 1)
    (he₀ : e*log (1/w) ≤ 1) (ht : 1 ≤ t) :
    factor e * log (11/δ) / (π*r) + 10^50/r*(512+8*log (3*10^16/r^2)) +
    4*(10^51/r*13) + 4*t*(10^51/r*(13+8*log (max w δ/δ))) ≤
      log (1/w)/(π*r) + 10^70/r*(t*loss r w δ) := by
  have hh := log_nonneg ((one_le_div hδ).mpr (le_max_right w δ))
  have h₁ := log_nonneg ((one_le_div hr).mpr hr')
  have h₂ : log (3*10^16/r^2) ≤ 3*10^16+2*log (1/r) := by
    rw [log_div (by norm_num) (by positivity),log_pow,one_div,log_inv]
    push_cast
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3*10^16)]
  have h₃ := short hw hw' hδ he he' he₀
  have h₄ : factor e * log (11/δ) / π ≤ log (1/w)/π + 15000*(1+log (max w δ/δ)) := by
    rw [←sub_le_iff_le_add',←sub_div,div_le_iff₀ pi_pos]
    linarith only [h₃,hh,mul_le_mul_of_nonneg_right Real.pi_gt_three.le
      (by positivity : 0 ≤ 1+log (max w δ/δ))]
  apply le_of_mul_le_mul_right _ hr
  simp only [←div_div,mul_add,add_mul,mul_right_comm (_/r) _ r,div_mul_cancel₀ _ hr.ne',
    mul_assoc _ ((_ / r)*_) r]
  unfold loss
  linarith only [h₄,h₂,ht,h₁,hh,mul_le_mul_of_nonneg_right ht h₁,mul_le_mul_of_nonneg_right ht hh]

end PairLog
end Moat
