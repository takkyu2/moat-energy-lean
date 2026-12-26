module

public import Moat.Ascent

/-! # Rounding errors for both periodic scales
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace Ascent
open Contour
variable {R B : ℕ} {x z r K β τ δ M C I κ c χ d : ℝ}

namespace Layout
variable (s : Layout x z R B)
include s

theorem bpos : 0 < B := lt_of_lt_of_le (Nat.mul_pos (by decide) s.ramp) s.run

theorem step : Atlas.step B ≤ 8*x^2/z^20 := by
  have hx := s.pos
  have hz := s.zpos
  have hb : 0 < (B:ℝ) := by exact_mod_cast s.bpos
  rw [Atlas.step,div_le_div_iff₀ hb (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right pi_lt_four.le (by positivity : 0 ≤ z^20),s.wide]

theorem rate : Mosaic.Ramp.rate R ≤ 2*x^2/z^10 := by
  have hx := s.pos
  have hz := s.zpos
  have hr : 0 < (R:ℝ) := by exact_mod_cast s.ramp
  rw [Mosaic.Ramp.rate,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right pi_lt_four.le (by positivity : 0 ≤ z^10),s.low]

theorem fraction : Mosaic.Ramp.fraction R B ≤ 8/z^10 := by
  have hx := s.pos
  have hz := s.zpos
  have hb : 0 < (B:ℝ) := by exact_mod_cast s.bpos
  rw [Mosaic.Ramp.fraction,div_le_div_iff₀ hb (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < x^2)
  linarith only [mul_le_mul_of_nonneg_right s.high (by positivity : 0 ≤ z^10),s.wide]

end Layout
namespace Zone
variable (s : Zone x z)
include s

theorem decay (hc : 0 ≤ c) (h : c ≤ d*z) {i : ℕ} (hi : 1 ≤ i) : c/z^i ≤ d := by
  have hz := s.zpos
  have hd := nonneg_of_mul_nonneg_left (hc.trans h) hz
  rw [div_le_iff₀ (by positivity)]
  exact h.trans (mul_le_mul_of_nonneg_left ((pow_one z).symm.le.trans
    (pow_le_pow_right₀ s.one hi)) hd)

theorem gain (hc : 0 ≤ c) (h : c ≤ d*z) {i : ℕ} (hi : i < 100) : c*(x*z^i) ≤ d := by
  have hz := s.zpos
  have hx := s.pos
  have hd := nonneg_of_mul_nonneg_left (hc.trans h) hz
  calc
    _ ≤ d*z*(x*z^i) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = d*(x*z^(i+1)) := by ring
    _ ≤ d := mul_le_of_le_one_right hd (s.use hi)

theorem gain₂ (hc : 0 ≤ c) (h : c ≤ d*z) {i : ℕ} (hi : i < 100) : c*(x^2*z^i) ≤ d := by
  have hz := s.zpos
  have hx := s.pos
  have hd := nonneg_of_mul_nonneg_left (hc.trans h) hz
  calc
    _ ≤ d*z*(x^2*z^i) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = d*(x^2*z^(i+1)) := by ring
    _ ≤ d := mul_le_of_le_one_right hd (s.square hi)

end Zone

def width (x z : ℝ) := x^2/z^2
def broad (x z : ℝ) := x^2*z^10
def inner (x z : ℝ) := x^2*z^22
def outer (z : ℝ) := 1/z^2

theorem Zone.width_pos (s : Zone x z) : 0 < width x z := by
  have := s.zpos
  have := s.pos
  unfold width
  positivity

theorem Zone.width_le (s : Zone x z) : width x z ≤ broad x z := by
  have hz := s.zpos
  unfold width broad
  field_simp
  exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ s.one)

theorem Zone.broad_le (s : Zone x z) : broad x z ≤ inner x z :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s.one (by decide)) (sq_nonneg x)

theorem Layout.fine (s : Layout x z R B) (_hd : 0 < d) (h : 16 ≤ d*z) :
    2*Atlas.step B ≤ d*width x z := by
  have hx := s.pos
  have hz := s.zpos
  calc
    _ ≤ 2*(8*x^2/z^20) := mul_le_mul_of_nonneg_left s.step (by norm_num)
    _ = 16/z^18*width x z := by unfold width; field_simp; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (s.toZone.decay (by norm_num) h (by decide)) s.width_pos.le

end Ascent
end Moat
