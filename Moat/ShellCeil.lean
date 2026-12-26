module

public import Moat.ShellMesh

/-! # Polynomial bounds on the normalized tube weights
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

def lowCap (Z x w : ℝ) := Z^2*x^4/w
def highCap (Z x w : ℝ) := Z^8/(w*x^16)
def absCap (Z w : ℝ) := Z^8/w^2

theorem column (hc : 1 ≤ C) (hd : 0 < δ) (hy : 1 ≤ y) (he : 1 ≤ y*δ) :
    Scatter.ceiling δ ≤ y ∧ colWidth δ C ≤ 4*C*y^2 := by
  have hp := zero_lt_one.trans_le hy
  have h₀ := zero_lt_one.trans_le hc
  have h₁ : Scatter.ceiling δ ≤ y := by
    rw [Scatter.ceiling,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul he two_le_pi (by norm_num) (by positivity)]
  have h₂ : C/δ ≤ C*y := by
    rw [div_le_iff₀ hd,mul_assoc]
    exact le_mul_of_one_le_right h₀.le he
  refine ⟨h₁,?_⟩
  rw [colWidth]
  have h₃ : C/δ+1 ≤ 2*(C*y) := by linarith only [h₂,one_le_mul_of_one_le_of_one_le hc hy]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 2)) h₁
    (ceiling_pos hd).le (by positivity)).trans_eq (by ring)

theorem coefficient (hc : 1 ≤ C) (hd : 0 < δ) (hy : 1 ≤ y) (he : 1 ≤ y*δ)
    (hi : 0 < I) (hz : 1 ≤ Z*I) :
    Tube.coeff δ C I ≤ 41*C*y^2*Z := by
  have hh := column hc hd hy he
  have hu : y ≤ C*y^2 := (le_self_pow₀ hy (by decide : 2 ≠ (0:ℕ))).trans
    (le_mul_of_one_le_left (sq_nonneg _) hc)
  have hc' := zero_lt_one.trans_le hc
  rw [Tube.coeff,div_le_iff₀ hi,mul_assoc _ Z]
  exact le_trans (by linarith only [hh.1,hh.2,hu] : _ ≤ 41*C*y^2)
    (le_mul_of_one_le_right (by positivity) hz)

theorem prices (c : Constants b Z L) (hx : 1 ≤ x)
    (hw : 0 < w) (hh : w*x^40 ≤ h) :
    Scatter.ceiling (margin (patch b x))/(w*retainI (ratio x)) ≤ lowCap Z x w ∧
    Tube.coeff (margin (patch b x)) (slope Z x) (retainI (ratio x))/(h/slope Z x)
      ≤ highCap Z x w := by
  have hz := c.pos
  have hp := zero_lt_one.trans_le hx
  have hc := slope_ge c.one hx
  have hi := retainI_pos (ratio_pos hx)
  have hi' := c.retained hx
  have hd := margin_pos (c.beta hx).1
  have hy : 1 ≤ Z*x^4 := one_le_mul_of_one_le_of_one_le c.one (one_le_pow₀ hx)
  have he : 1 ≤ Z*x^4*margin (patch b x) := by
    apply le_of_mul_le_mul_left _ hp
    have hs := c.spread hx
    unfold slope at hs
    linarith only [hs,hp]
  have ht := (column hc hd hy he).1
  have hm := coefficient hc hd hy he hi hi'
  constructor
  · rw [lowCap,div_le_div_iff₀ (by positivity) hw]
    have hu := le_mul_of_one_le_right (by positivity : 0 ≤ Z*x^4*w) hi'
    linarith only [mul_le_mul_of_nonneg_right ht hw.le,hu]
  · have hn := lt_of_lt_of_le (by positivity : 0 < w*x^40) hh
    have hs := zero_lt_one.trans_le hc
    rw [highCap,div_le_div_iff₀ (by positivity) (by positivity),←mul_div_assoc,
      le_div_iff₀ hs]
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hm (by positivity)) hs.le)
      (le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity)))
    unfold slope
    have hu : 41 ≤ Z^3*x^6 := calc
      _ ≤ Z := by linarith only [c.big]
      _ ≤ Z^3 := le_self_pow₀ c.one (by decide)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hx)
    linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ Z^5*w*x^34 by positivity)]

end LogShell
end Moat
