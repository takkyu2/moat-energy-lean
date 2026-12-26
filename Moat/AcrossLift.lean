module

public import Moat.AcrossScale

/-! # A bounded total-momentum multiplier with a variable denominator
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Across
open Moat.Chords Moat.Side
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {d t r u v : ℝ}


def lift (d : ℝ) (P : Site L) := Chords.extend (300000/d) (datum d) P / scale d P

theorem extension_bound (hd : 0 < d) (hd' : d ≤ 1) (P : Site L) :
    Chords.extend (300000/d) (datum d) P ≤ scale d P := by
  let z := Chords.witness (300000/d) (datum d) P
  have hx : 0 < scale d (z.1+z.2) := hd.trans_le (scale_le ..)
  have hh : datum d z.1 z.2 ≤ scale d (z.1+z.2) :=
    mul_le_of_le_one_right hx.le (cross_range ..).2
  have hg := (abs_le.mp (scale_step d (z.1+z.2) P)).2
  rw [gap_comm] at hg
  have hz : 1 ≤ 300000/d := (le_div_iff₀ hd).mpr (by linarith)
  have ha : 0 ≤ distanceTo P (best P) := add_nonneg (radius_nonneg ..) (gap_nonneg ..)
  have he : gap P (z.1+z.2) ≤ distanceTo P z + distanceTo P (best P) :=
    (le_add_of_nonneg_left (radius_nonneg ..)).trans (le_add_of_nonneg_right ha)
  rw [Chords.extend,max_le_iff]
  refine ⟨?_,hd.le.trans (scale_le ..)⟩
  change datum d z.1 z.2 - 300000/d * (distanceTo P z + distanceTo P (best P)) ≤ _
  linarith only [hh,hg,he,le_mul_of_one_le_left ((gap_nonneg ..).trans he) hz]

theorem lift_range (hd : 0 < d) (hd' : d ≤ 1) (P : Site L) :
    0 ≤ lift d P ∧ lift d P ≤ 1 := by
  have hs := hd.trans_le (scale_le d P)
  exact ⟨div_nonneg (le_max_right ..) hs.le,
    (div_le_one hs).mpr (extension_bound hd hd' P)⟩

theorem lift_recover (hd : 0 < d) (hd' : d ≤ 1) (k l : Site L) :
    d*scale d (k+l)*|cross d k l-lift d (k+l)| ≤ 600000*radius k l := by
  have hs := hd.trans_le (scale_le d (k+l))
  have he := (compatible hd hd').error (by positivity) k l
  rw [mul_assoc,←abs_of_pos hs,←abs_mul,mul_sub,lift,mul_div_cancel₀ _ hs.ne']
  exact (mul_le_mul_of_nonneg_left he hd.le).trans_eq (by field_simp;ring)

theorem lift_move (hd : 0 < d) (hd' : d ≤ 1) (P Q : Site L) :
    d*scale d P * |lift d P-lift d Q| ≤ 700000*gap P Q := by
  have hp := hd.trans_le (scale_le d P)
  have hq := hd.trans_le (scale_le d Q)
  let F : Site L → ℝ := Chords.extend (300000/d) (datum d)
  have he : scale d P * (lift d P-lift d Q) =
      (F P-F Q) - (scale d P-scale d Q)*lift d Q := by
    unfold lift F
    field_simp
    ring
  have hm : |(scale d P-scale d Q)*lift d Q| ≤ gap P Q := by
    rw [abs_mul,abs_of_nonneg (lift_range hd hd' Q).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (lift_range hd hd' Q).2).trans (scale_step ..)
  rw [mul_assoc,←abs_of_pos hp,←abs_mul,he]
  refine (mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add
    (extend_lip (by positivity : 0 ≤ 300000/d) (datum d) P Q) hm)) hd.le).trans ?_
  field_simp
  nlinarith only [hd',gap_nonneg P Q]

theorem lift_support (hd : 0 < d) (hd' : d ≤ 1) {P : Site L} (he : lift d P ≠ 0) :
    cross d (best P).1 (best P).2 ≠ 0 := by
  have hh := (compatible hd hd').support (by positivity) P
  intro hn
  unfold datum at hh
  rw [hn,mul_zero] at hh
  exact he (by unfold lift datum;rw [le_antisymm hh.2 hh.1,zero_div])

end Across
end Moat
