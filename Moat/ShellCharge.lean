module

public import Moat.ShellCeil

/-! # A summable correction to the sharp multiplier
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

def penalty (Z L : ℝ) := 127/phaseI + 384*Z^10*L
def bending (Z L : ℝ) := 16*Z^2*(1/phaseI + penalty Z L)

theorem penalty_pos (hl : 256 ≤ L) (Z : ℝ) : 0 < penalty Z L := by
  have := phaseI_pos
  have : 0 < L := by linarith
  unfold penalty; positivity

theorem ratio_seven (hx : 1 ≤ x) : 1/(ratio x)^7 ≤ 1+127/x := by
  have hp := zero_lt_one.trans_le hx
  have ha (n : ℕ) : (1+1/x)^n ≤ 1+(2^n-1)/x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_succ]
      refine (mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1+1/x)).trans ?_
      field_simp
      linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=n)))]
  rw [show 1/(ratio x)^7 = (1/ratio x)^7 by rw [div_pow,one_pow],show 1/ratio x = 1+1/x by unfold ratio;field_simp]
  convert ha 7 using 1
  norm_num

theorem height_bound (hz : 1 ≤ Z) (hx : 1 ≤ x) :
    cap (slope Z x) ≤ 16*Z^2*x^10 := by
  have he := slope_ge hz hx
  rw [show 16*Z^2*x^10 = 16*slope Z x ^ 2 by unfold slope;ring,cap]
  nlinarith

theorem multiplier (hx : 1 ≤ x) (hw : 0 < w) (N : ℕ) (t : ℝ) :
    t^4*(N*w^2/(ratio x)^4)/(w*retainI (ratio x)) ≤
    (N*t^4*w)*(1/phaseI + (127/phaseI)/x) := by
  have hp := zero_lt_one.trans_le hx
  have hi := phaseI_pos
  have hr := ratio_pos hx
  refine le_trans ?_ (b:= (N*t^4*w/phaseI)*(1+127/x)) (le_of_eq (by ring))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (ratio_seven hx) (by positivity))
  unfold retainI
  field_simp

theorem cost (hz : 1 ≤ Z) (hx : 1 ≤ x) (hw : 0 < w) (ht : t^2 = N*L*w^2) :
    t^4*(N*w^2/(ratio x)^4)/(w*retainI (ratio x)) +
        6*(highCap Z x w*(t^6*(4*cap (slope Z x)))) ≤
      (N*t^4*w)*(1/phaseI + penalty Z L/x) := by
  have hp := zero_lt_one.trans_le hx
  have he := height_bound hz hx
  rw [penalty,add_div,←add_assoc (1/phaseI),mul_add _ (1/phaseI + _)]
  refine add_le_add (multiplier hx hw N t) ?_
  have h₀ : 0 ≤ highCap Z x w := by unfold highCap;positivity
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
      (by norm_num : (0:ℝ) ≤ 4)) (by positivity : 0 ≤ t^6)) h₀) (by norm_num : (0:ℝ) ≤ 6)) ?_
  have h₁ : (N*t^4*w)*(384*Z^10*L/x) = 384*Z^10*t^6/(w*x) := by
    rw [show t^6 = t^4*t^2 by ring,ht];field_simp
  rw [h₁,highCap]
  refine le_trans (b:=384*Z^10*t^6/(w*x^6)) (le_of_eq (by field_simp;ring)) ?_
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hx (by decide)) hw.le)

end LogShell
end Moat
