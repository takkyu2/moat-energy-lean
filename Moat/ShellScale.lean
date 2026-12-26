module

public import Moat.ShellCharge
public import Moat.ShellSize

/-! # Uniform scalar comparisons on all windows of the partition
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

variable {i : Fin N}

theorem bend_bound (hz : 1 ≤ Z) (hx : 1 ≤ x) (hw : 0 < w) (hL : 256 ≤ L)
    (hd : D*x^40 ≤ 1/Z^4) (hd' : 0 < D)
    (he : E ≤ (N*t^4*w)*(1/phaseI + penalty Z L/x)) :
    cap (slope Z x) * D^2 * E ≤ (bending Z L * (N*t^4*w))/x^2 := by
  have hp := zero_lt_one.trans_le hx
  have hz' := zero_lt_one.trans_le hz
  have hi := phaseI_pos
  have hu := penalty_pos hL Z
  have hh : D*x^6 ≤ 1 := calc
    _ ≤ D*x^40 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide)) hd'.le
    _ ≤ 1/Z^4 := hd
    _ ≤ 1 := div_le_self zero_le_one (one_le_pow₀ hz)
  have h₁ : cap (slope Z x) * D^2 ≤ 16*Z^2/x^2 := by
    rw [le_div_iff₀ (by positivity)]
    have ha := pow_le_pow_left₀ (by positivity) hh 2
    linarith only [mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 16*Z^2),
      mul_le_mul_of_nonneg_right (height_bound hz hx) (by positivity : 0 ≤ D^2*x^2)]
  have h₂ := he.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_self hu.le hx))
    (by positivity : 0 ≤ N*t^4*w))
  exact ((mul_le_mul_of_nonneg_left h₂ (mul_nonneg (cap_pos _).le (sq_nonneg _))).trans
    (mul_le_mul_of_nonneg_right h₁ (by positivity))).trans_eq (by rw [bending];ring)

theorem scalar_lower (c : Constants b Z L) (hx : 1 ≤ x) (hw : 0 < w)
    (hh : Z^2*w*x^40 ≤ h) :
    w*x^40 ≤ h ∧ 16*x*slope Z x*w ≤ h := by
  have hz := c.pos
  have hp := zero_lt_one.trans_le hx
  constructor
  · refine le_trans ?_ hh
    rw [mul_assoc (Z^2)]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ c.one)
  refine le_trans ?_ hh
  unfold slope
  have he := mul_le_mul (show 16 ≤ Z by linarith only [c.big])
    (pow_le_pow_right₀ hx (by decide : 6 ≤ (40:ℕ))) (by positivity) hz.le
  linarith only [mul_le_mul_of_nonneg_right he (mul_pos hz hw).le]

theorem scalar_upper (c : Constants b Z L) (hx : 1 ≤ x)
    (hd : D*x^40 ≤ 1/Z^4) (hd' : 0 < D) :
    32*x*(slope Z x)^2*D ≤ 1 := by
  have hz := c.pos
  have hp := zero_lt_one.trans_le hx
  have he : 32*x^11 ≤ Z^2*x^40 := mul_le_mul
    ((by linarith only [c.big] : 32 ≤ Z).trans (le_self_pow₀ c.one (by decide)))
    (pow_le_pow_right₀ hx (by decide)) (by positivity) (by positivity)
  unfold slope
  linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ Z^2*D),
    (le_div_iff₀ (by positivity : 0 < Z^4)).mp hd]

theorem mesh (hz : 1 ≤ Z) (hx : 1 ≤ x) (hn : x ≤ N)
    (h : 2*Atlas.step B*(Z*N^5) ≤ w) : 2*Atlas.step B*slope Z x ≤ w := by
  have hp := zero_lt_one.trans_le hx
  have := Atlas.step_pos B
  have := zero_lt_one.trans_le hz
  apply le_trans _ h
  unfold slope
  gcongr

end LogShell
end Moat
