module

public import Moat.LZSecond

/-! # The logarithm in the two-dimensional resolvent difference
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Balance

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ
variable {a b t : ℝ} {q : Momentum}

def primitive (a b r : ℝ) := (log (r^2+a) - log (r^2+b))/2
def slope (a b r : ℝ) := r * (1/(r^2+a) - 1/(r^2+b))

theorem derivative (ha : 0 < a) (hb : 0 < b) (r : ℝ) :
    HasDerivAt (primitive a b) (slope a b r) r := by
  have hu := (hasDerivAt_id' r).pow 2
  have h₀ := (hu.add_const a).log (show r^2+a ≠ 0 by positivity)
  have h₁ := (hu.add_const b).log (show r^2+b ≠ 0 by positivity)
  convert! (h₀.sub h₁).div_const 2 using 1
  norm_num [slope]
  ring

theorem limit (ha : 0 < a) (hb : 0 < b) :
    Tendsto (primitive a b) atTop (𝓝 0) := by
  have he : Tendsto (fun r : ℝ => r^2+b) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right hb.le) (tendsto_pow_atTop two_ne_zero)
  have h₀ : Tendsto (fun r : ℝ => (a-b)/(r^2+b)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop he
  have hh : Tendsto (fun r : ℝ => (r^2+a)/(r^2+b)) atTop (𝓝 1) := by
    have hu := h₀.const_add 1
    rw [add_zero] at hu
    refine hu.congr' (Eventually.of_forall fun r => ?_)
    dsimp
    field_simp
    ring
  have ht := (hh.log one_ne_zero).div_const 2
  rw [log_one,zero_div] at ht
  refine ht.congr' (Eventually.of_forall fun r => ?_)
  dsimp [primitive]
  rw [log_div (by positivity) (by positivity)]

theorem radial_integral (ha : 0 < a) (hab : a < b) :
    (∫ r in Set.Ioi (0:ℝ), slope a b r) = (log b - log a)/2 := by
  have hb := ha.trans hab
  have hn (r : ℝ) (hr : r ∈ Set.Ioi (0:ℝ)) : 0 ≤ slope a b r :=
    mul_nonneg (le_of_lt hr) (sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
      (add_le_add_right hab.le _)))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ => derivative ha hb r) hn (limit ha hb)]
  simp only [primitive,zero_pow two_ne_zero,zero_add]
  ring

end Balance
end Moat
