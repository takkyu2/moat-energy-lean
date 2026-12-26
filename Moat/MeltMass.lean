module

public import Moat.MeltResolvent

/-! # The logarithmic mass shift in the diagonal coefficient
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Melt

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ

variable {a s : ℝ} {q : Momentum}

variable {m w : ℝ}

def fixedRow (q : Momentum) (m w : ℝ) :=
  (∫ k in zone, 1/(h₂ (Q-q) k + w^2*m)) / (2*π)^2 - log (1/w)/(π*J q)

def constantRow (q : Momentum) (m : ℝ) := R q - log m / (2*π*J q)

theorem fixed_identity (q : Momentum) (hm : 0 < m) (hw : 0 < w) :
    fixedRow q m w - constantRow q m = reduced q (w * √m) - R q := by
  unfold fixedRow constantRow reduced normalized green
  rw [mul_pow w (√m),sq_sqrt hm.le,one_div w,one_div (w * √m),log_inv,log_inv,log_mul hw.ne'
    (sqrt_pos.mpr hm).ne',log_sqrt hm.le]
  ring

theorem fixed_rate (hq : q ∈ curve) (hj : 0 < J q) (hm : 0 < m) (hw : 0 < w)
    (hb : w * √m ≤ 1) :
    |fixedRow q m w - constantRow q m| ≤ rate / (J q)^3 * (w * √m) := by
  rw [fixed_identity q hm hw]
  exact bound hq hj (by positivity) hb

theorem fixed_limit (hq : q ∈ curve) (hj : 0 < J q) (hm : 0 < m) :
    Tendsto (fixedRow q m) (𝓝[>] 0) (𝓝 (constantRow q m)) := by
  have ht : Tendsto (fun w => w * √m) (𝓝[>] 0) (𝓝 (0:ℝ)) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
      (tendsto_id.mul_const (√m) : Tendsto _ (𝓝 (0:ℝ)) _))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun w => rate / (J q)^3 * (w * √m)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds zero_lt_one)]
      with w hw hb
    exact (Real.norm_eq_abs _).trans_le (fixed_rate hq hj hm hw hb.le)
  simpa using ht.const_mul (rate / (J q)^3)

end Melt
end Moat
