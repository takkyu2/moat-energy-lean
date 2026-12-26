module

public import Moat.ShearGap
public import Moat.ShearTangent
public import Moat.TrioLog

/-! # Sharp comparison with the oblique quadratic form in one of the two charts
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Shear
open Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L}
    {x y a b c d t e δ u v : ℝ}

open Moat.Chords
variable {k q l p z : Site L} {r h α β η : ℝ}

variable {B H T : ℝ}

open Moat.Trio


theorem square_error (hh : 0 ≤ h) (he : 0 ≤ e) (he' : e ≤ 1)
    (hy : y ≤ h) (hx : |x| ≤ y + 7*e*h) : x^2 ≤ y^2 + 63*e*h^2 := by
  have hu := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hu
  linarith only [hu,mul_le_mul_of_nonneg_right hy (mul_nonneg he hh),
    mul_le_mul_of_nonneg_right (pow_le_of_le_one he he' (by decide : 2 ≠ 0)) (sq_nonneg h)]

theorem local_error (hh : 0 ≤ h) (he : 0 ≤ e) (he' : e ≤ 1)
    (hB : B^2*h ≤ e) (hs : step L ≤ e*h)
    (hk : height k ≤ e*h) (hl : height l ≤ e*h)
    (hu : |s k.2| * B ≤ e) (hv : |Chords.c k.1| * B ≤ e)
    (hz : Box B h z) (hx : height (k+z) ≤ h) (hy : height (l-z) ≤ h) :
    node z.1 ^ 2 + linear l z ^ 2 ≤ height (k+z)^2 + height (l-z)^2 + 126*e*h^2 := by
  have h₁ {x : ℝ} (ht : |x| ≤ B*h) : x^2 ≤ e*h := by
    have hm := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs,mul_pow] at hm
    linarith only [hm,mul_le_mul_of_nonneg_right hB hh]
  have h₂ : |node z.1| ≤ height (k+z) + 7*e*h := by
    linarith only [first_tip k z,first_linear k z,hk,hs,h₁ hz.1,h₁ hz.2,
      mul_le_mul_of_nonneg_left hz.1 (abs_nonneg (Chords.c k.1)),
      mul_le_mul_of_nonneg_left hz.2 (abs_nonneg (s k.2)),
      mul_le_mul_of_nonneg_right hu hh,mul_le_mul_of_nonneg_right hv hh]
  have h₃ : |linear l z| ≤ height (l-z) + 7*e*h := by
    linarith only [second_linear l z,hl,hs,h₁ hz.1,h₁ hz.2,mul_nonneg he hh]
  linarith only [square_error hh he he' hx h₂,square_error hh he he' hy h₃]

theorem point (hδ : 0 < δ) (hh : δ ≤ h) (he : 0 ≤ e) (he' : e ≤ 1)
    (hB : B^2*h ≤ e) (hs : step L ≤ e*h)
    (hk : height k ≤ e*h) (hl : height l ≤ e*h)
    (hu : |s k.2| * B ≤ e) (hv : |Chords.c k.1| * B ≤ e)
    (hz : Box B h z) (hx : height (k+z) ≤ h) (hy : height (l-z) ≤ h)
    (hh' : h^2 ≤ δ^2 + height (k+z)^2 + height (l-z)^2) :
    Trio.inverse δ (k+l) (k+z) ≤ (1+126*e) * model δ (s l.1) (s l.2) z := by
  rw [Trio.inverse,add_sub_add_left_eq_sub,model,line,←one_div,←mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hm := local_error (hδ.le.trans hh) he he' hB hs hk hl hu hv hz hx hy
  rw [linear] at hm
  linarith only [hm,mul_le_mul_of_nonneg_left hh' he]

end Shear
end Moat
