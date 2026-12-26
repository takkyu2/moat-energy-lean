module

public import Moat.ShellCeil

/-! # Uniform size, absolute row and residual rates on a single window
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace LogShell

open Moat.Weave Moat.Duet
variable {B N : ℕ} [NeZero B] {Q p q k : Site B} {A T : Kernel B}
    {f b : Site B → ℝ} {P H w x y t a d E : ℝ}

open Scatter Atlas Tube Contour
variable {Z L β K δ C ε r U h D W M F A₀ I : ℝ}

variable {b : ℝ}

theorem abs_dominates (c : Constants b Z L) (hx : 1 ≤ x)
    (hw : 0 < w) (hh : w*x^40 ≤ h) (hw' : w*x^4 ≤ 1) :
    highCap Z x w ≤ absCap Z w ∧ lowCap Z x w ≤ absCap Z w ∧ 4/h^2 ≤ absCap Z w := by
  have hz := c.pos
  have hp := zero_lt_one.trans_le hx
  have hw₀ : w ≤ 1 := (le_mul_of_one_le_right hw.le (one_le_pow₀ hx)).trans hw'
  have hh₀ : w ≤ h := (le_mul_of_one_le_right hw.le (one_le_pow₀ hx)).trans hh
  have hz₀ : 4 ≤ Z^8 := (by linarith only [c.big] : 4 ≤ Z).trans (le_self_pow₀ c.one (by decide))
  unfold highCap lowCap absCap
  refine ⟨div_le_div_of_nonneg_left (by positivity) (by positivity) ?_,?_,
    div_le_div₀ (by positivity) hz₀ (by positivity) (pow_le_pow_left₀ hw.le hh₀ 2)⟩
  · rw [sq]
    exact mul_le_mul_of_nonneg_left (hw₀.trans (one_le_pow₀ hx)) hw.le
  · rw [div_le_div_iff₀ hw (by positivity)]
    have hm := mul_le_of_le_one_right (by positivity : 0 ≤ Z^2) hw'
    have hn := pow_le_pow_right₀ c.one (by decide : 2 ≤ (8:ℕ))
    linarith only [mul_le_mul_of_nonneg_right (hm.trans hn) hw.le]

theorem size (hz : 1 ≤ Z) (hx : 1 ≤ x) (hw : 0 < w) (hh : w*x^40 ≤ h) (t : ℝ) :
    sizeBound t (t^4 * lowCap Z x w) (highCap Z x w) (4/h^2) ≤
      (576*Z^8 * (t^6/w^3))/x^2 := by
  have hp := zero_lt_one.trans_le hx
  have hz' := zero_lt_one.trans_le hz
  have hn := lt_of_lt_of_le (by positivity : 0 < w*x^40) hh
  have he : 4/h^2 ≤ 4/(w*x^40)^2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (by positivity) hh 2)
  have hf : lowCap Z x w ≤ Z^8*x^4/w := by
    unfold lowCap
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hz (by decide : 2 ≤ (8:ℕ))) (by positivity)) hw.le
  have hm : highCap Z x w ≤ Z^8*x^4/w := by
    unfold highCap
    rw [div_le_div_iff₀ (by positivity) hw]
    linarith only [le_mul_of_one_le_right (show 0 ≤ Z^8*w by positivity)
      (one_le_pow₀ (n:=20) hx)]
  refine le_trans (b:=sizeBound t (t^4*(Z^8*x^4/w)) (Z^8*x^4/w) (4/(w*x^40)^2)) ?_ ?_
  · unfold sizeBound
    have h₀ : 0 < highCap Z x w := by unfold highCap;positivity
    have h₁ : 0 < lowCap Z x w := by unfold lowCap;positivity
    gcongr
  · unfold sizeBound
    field_simp
    linarith only [le_mul_of_one_le_right (show 0 ≤ t^6 by positivity)
      (one_le_pow₀ (n:=74) hx)]

theorem defect (hx : 1 ≤ x) (hw : 0 < w) (Z t : ℝ) :
    24*highCap Z x w*t^6 ≤ (24*Z^8*(t^6/w))/x^2 := by
  have hp := zero_lt_one.trans_le hx
  have hh : highCap Z x w ≤ Z^8/(w*x^2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide)) hw.le)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 24))
    (show 0 ≤ t^6 by positivity)).trans_eq ?_
  ring

end LogShell
end Moat
