module

public import Moat.ShellTubes

/-! # Choosing the angular, radial and mesh margins simultaneously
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

def slope (Z x : ℝ) := Z*x^5
def tolerance (x : ℝ) := 1/(16*x)
def patch (b x : ℝ) := b/x

structure Constants (b Z L : ℝ) : Prop where
  large : 256 ≤ L
  room : L ≤ Z
  small : 0 < b
  third : b ≤ 1/3
  angular : 40 ≤ Z*margin b
  integral : 8 ≤ Z*phaseI
  charts : ∀ x : ℝ, 1 ≤ x →
    ratio x * phaseI ≤ π * ∑ e : Arc, ∫ z in core (b/x), integrand e z

theorem choose_constants (hl : 256 ≤ L) : ∃ b Z, Constants b Z L := by
  obtain ⟨b,hb,hb',h⟩ := choose_core
  refine ⟨b,max L (max (40/margin b) (8/phaseI)),hl,le_max_left ..,hb,hb',?_,?_,h⟩
  · rw [←div_le_iff₀ (margin_pos hb)]
    exact le_trans (le_max_left ..) (le_max_right ..)
  rw [←div_le_iff₀ phaseI_pos]
  exact le_trans (le_max_right ..) (le_max_right ..)

namespace Constants
variable {b : ℝ} (c : Constants b Z L)
include c

theorem big : 256 ≤ Z := c.large.trans c.room
theorem one : 1 ≤ Z := by linarith only [c.big]
theorem pos : 0 < Z := zero_lt_one.trans_le c.one

theorem retained (hx : 1 ≤ x) : 1 ≤ Z * retainI (ratio x) := by
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (ratio_ge hx) 3
  rw [retainI]
  linarith only [mul_le_mul he c.integral (by norm_num) (by positivity)]

theorem beta (hx : 1 ≤ x) : 0 < patch b x ∧ patch b x ≤ 1/3 :=
  ⟨div_pos c.small (zero_lt_one.trans_le hx),(div_le_self c.small.le hx).trans c.third⟩

theorem spread (hx : 1 ≤ x) : 40*x ≤ slope Z x * margin (patch b x) := by
  have hp := zero_lt_one.trans_le hx
  refine (mul_le_mul_of_nonneg_right c.angular hp.le).trans_eq ?_
  unfold slope margin patch
  field_simp

theorem budget (hx : 1 ≤ x) : 4*π ≤ (ratio x)^4*L := by
  have he := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
    (ratio_ge hx) 4) c.large (by norm_num) (by positivity)
  linarith only [he,pi_le_four]

end Constants

theorem slope_ge (hz : 1 ≤ Z) (hx : 1 ≤ x) : 1 ≤ slope Z x :=
  one_le_mul_of_one_le_of_one_le hz (one_le_pow₀ hx)

theorem tol (hx : 1 ≤ x) :
    0 < tolerance x ∧ tolerance x ≤ 1/2 ∧ 3*(4*x)*tolerance x ≤ 1 ∧
    ratio x*(1+6*tolerance x) ≤ 1 ∧ 2*tolerance x ≤ 1-ratio x := by
  have hp := zero_lt_one.trans_le hx
  unfold ratio tolerance
  refine ⟨by positivity,?_,?_,?_,?_⟩ <;> field_simp <;> linarith

theorem gap (hx : 1 ≤ x) (hc : 1 ≤ C) (hs : 40*x ≤ C*δ) :
    2/C ≤ tolerance x*δ := by
  have hp := zero_lt_one.trans_le hx
  have hc' := zero_lt_one.trans_le hc
  rw [tolerance]
  field_simp
  linarith

end LogShell
end Moat
