module

public import Moat.RibbonRate

/-! # Pointwise stability for the inverse energy, response and its two positive parts
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Gauge

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber Tiles Atlas Ribbon
variable {L : ℕ} [NeZero L] {K : Site L}
local notation "𝑽" => Moat.volume L
variable {α B ρ : ℝ} {f : Site L → ℝ}
set_option exponentiation.threshold 5000

open Chords
open Shear hiding Arc
open Drift hiding step radial
variable {u : ℝ × ℝ} {q k : Momentum} {a b c d r m : ℝ}

variable {G : Momentum → ℝ → ℝ} {H : ℝ × ℝ → ℝ} {o : Bool}

structure Pair (x c d a b : ℝ) : Prop extends Small x where
  left : x ≤ c
  right : x ≤ d
  cap_left : c ≤ 16
  cap_right : d ≤ 16
  dc : |c-d| ≤ x^35
  dt : |a^2-b^2| ≤ x^34

theorem fraction (hx : 0 < x) (ha : x ≤ a) (hb : x ≤ b) (c d : ℝ) :
    |c/a-d/b| ≤ |c-d|/x + |c| * |a-b|/x^2 := by
  have ha' := hx.trans_le ha
  have hb' := hx.trans_le hb
  rw [show c/a-d/b = (c-d)/b + c*(b-a)/(a*b) by field_simp;ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_div,abs_of_pos hb',abs_div,abs_mul,abs_sub_comm b a,abs_of_pos (mul_pos ha' hb')]
  exact add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) hx hb)
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by rw [sq];gcongr))

variable (h : Pair x c d a b)
include h

theorem Pair.den_left : x ≤ a^2+c := h.left.trans (le_add_of_nonneg_left (sq_nonneg _))
theorem Pair.den_right : x ≤ b^2+d := h.right.trans (le_add_of_nonneg_left (sq_nonneg _))
theorem Pair.den_diff : |(a^2+c)-(b^2+d)| ≤ x^33 := by
  rw [show (a^2+c)-(b^2+d) = a^2-b^2+(c-d) by ring]
  refine (abs_add_le ..).trans ?_
  linarith only [h.dc,h.dt,h.mono (i:=34) (j:=35),h.drop (i:=33) (j:=34) (C:=2)]

theorem Pair.green : |1/(a^2+c)-1/(b^2+d)| ≤ x^31 := by
  have hx := h.pos
  refine (fraction hx h.den_left h.den_right 1 1).trans ?_
  rw [sub_self,abs_zero,zero_div,zero_add,abs_one,one_mul,div_le_iff₀ (by positivity),←pow_add]
  exact h.den_diff

theorem Pair.rad : |radial c a-radial d b| ≤ x^30 := by
  have hx := h.pos
  refine (fraction hx h.den_left h.den_right c d).trans ?_
  have hh : |c| ≤ 16 := by rw [abs_of_pos (hx.trans_le h.left)]; exact h.cap_left
  refine (add_le_add (div_le_div_of_nonneg_right h.dc hx.le)
      (div_le_div_of_nonneg_right (mul_le_mul hh h.den_diff (abs_nonneg _) (by norm_num))
        (sq_nonneg x))).trans ?_
  rw [show x^35/x = x^34 by field_simp,show 16*x^33/x^2 = 16*x^31 by field_simp]
  linarith only [h.mono (i:=31) (j:=34),h.drop (i:=30) (j:=31) (C:=17)]

theorem Pair.square : |radial c a^2-radial d b^2| ≤ x^29 := by
  have hc := h.pos.trans_le h.left
  have hd := h.pos.trans_le h.right
  rw [sq_sub_sq,abs_mul,abs_of_pos (add_pos (radial_pos hc a) (radial_pos hd b))]
  have hh : radial c a+radial d b ≤ 2 := by linarith only [radial_le_one hc a,radial_le_one hd b]
  exact (mul_le_mul hh h.rad (abs_nonneg _) (by norm_num)).trans (h.drop (i:=29))

theorem Pair.half_true : |part true c a - part true d b| ≤ x^27 := by
  have hx := h.pos
  have hc := hx.trans_le h.left
  have hc' : |radial c a^2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (radial_pos hc _).le (radial_le_one hc _)
  refine (fraction hx h.left h.right (radial c a^2) (radial d b^2)).trans ?_
  refine (add_le_add (div_le_div_of_nonneg_right h.square hx.le)
    (div_le_div_of_nonneg_right (mul_le_mul hc' h.dc (abs_nonneg _) zero_le_one) (sq_nonneg _))).trans ?_
  rw [one_mul,show x^29/x = x^28 by field_simp,show x^35/x^2 = x^33 by field_simp]
  linarith only [h.mono (i:=28) (j:=33),h.drop (i:=27) (j:=28) (C:=2)]

theorem Pair.part_diff (o : Bool) : |part o c a - part o d b| ≤ x^26 := by
  cases o
  · rw [abs_le]
    constructor <;> linarith only [sum_parts (h.pos.trans_le h.left) a,
      sum_parts (h.pos.trans_le h.right) b,abs_le.mp h.half_true,abs_le.mp h.green,
      h.mono (i:=27) (j:=31),h.drop (i:=26) (j:=27) (C:=2)]
  exact h.half_true.trans h.mono

end Gauge
end Moat
