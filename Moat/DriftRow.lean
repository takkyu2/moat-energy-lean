module

public import Moat.MeltMass
public import Moat.DriftMass
public import Moat.DriftEstimate

/-! # The uniform continuum rows (MA2) and (MF3)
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

variable {w m : ℝ}

def total (p : Momentum) (w t : ℝ) (k : Momentum) :=
  h₂ (Q-p) k + w^2*(t^2 + cost p + cost k + cost (Q-p-k))

def full (p : Momentum) (w t : ℝ) := (∫ k in zone, 1 / total p w t k) / (2*π)^2

def main (q : Momentum) (w m : ℝ) := log (1/w)/(π*J q) + Melt.constantRow q m

theorem compare (h : Params x p q) (hw : 0 < w) (hm : 0 < m)
    (ha : x^805 ≤ w * √m) (hb : w * √m ≤ x^100) {z : Momentum → ℝ}
    (hz : Change x (w * √m) q z) :
    |average p (w * √m) z - main q w m| ≤ x^18 := by
  have he := estimate h ha hb hz
  have hh : main q w m = log (1/(w*√m))/(π*J q) + R q := by
    rw [main,Melt.constantRow,one_div w,one_div (w * √m),log_inv,log_inv,
      log_mul hw.ne' (sqrt_pos.mpr hm).ne',log_sqrt hm.le]
    ring
  rwa [hh,← sub_sub]

theorem ma2 (h : Params x p q) (hw : 0 < w) (ht : t ≠ 0)
    (ha : x^805 ≤ w * |t|) (hb : w * |t| ≤ x^100) :
    |(∫ k in zone, 1/(h₂ (Q-p) k + (w*t)^2))/(2*π)^2 -
      (log (1/w)/(π*J q) + (R q - log |t|/(π*J q)))| ≤ x^18 := by
  have he := compare h hw (sq_pos_of_ne_zero ht)
    (by simpa only [sqrt_sq_eq_abs] using ha) (by simpa only [sqrt_sq_eq_abs] using hb)
    (static h.toSmall q _)
  have hm : main q w (t^2) = log (1/w)/(π*J q) + (R q - log |t|/(π*J q)) := by
    rw [main,Melt.constantRow,log_pow,log_abs]
    norm_num
    ring
  rw [hm,average,sqrt_sq_eq_abs] at he
  simpa only [inverseRow,denom,Pi.zero_apply,add_zero,mul_pow,sq_abs] using he

theorem total_eq (p q : Momentum) (w t : ℝ) (hc : 0 < cost q) :
    total p w t = denom p (w * √(t^2 + 2*cost q)) (shiftCost p q w) := by
  ext k
  rw [total,denom,shiftCost,mul_pow w (√(t^2+2*cost q)),sq_sqrt (by positivity)]
  ring

theorem mf3 (h : Params x p q) (hw : 0 < w) (hw' : w^2 ≤ x^1590)
    (ha : x^805 ≤ w * √(t^2 + 2*cost q)) (hb : w * √(t^2 + 2*cost q) ≤ x^100) :
    |full p w t - main q w (t^2 + 2*cost q)| ≤ x^18 := by
  have hc : 0 < cost q := mul_pos (by positivity) (h.pos.trans_le h.lower)
  have he := compare h hw (show 0 < t^2+2*cost q by positivity) ha hb (shift_change h ha hw')
  rw [full,total_eq p q w t hc]
  exact he

end Drift
end Moat
