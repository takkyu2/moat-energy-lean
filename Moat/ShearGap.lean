module

public import Moat.ShearAngle

/-! # From chord proximity to bounds for both centered coordinates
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


def Box (B h : ℝ) (z : Site L) := |node z.1| ≤ B*h ∧ |node z.2| ≤ B*h

theorem box (hh : 0 ≤ h) (hs : step L ≤ h)
    (hr : 0 < r) (hr' : r ≤ 1) (hb : 10^8 ≤ B*r)
    (hg : gap k (k+z) ≤ 1000000*h/r) : Box B h z := by
  have ha : gap z 0 ≤ 2*gap k (k+z) := by
    have he := gap_shift (k+z) k (-k)
    rwa [add_right_comm,add_neg_cancel,zero_add,gap_comm (k+z)] at he
  have hw : 12*gap z 0 + step L ≤ B*h := by
    rw [le_div_iff₀ hr] at hg
    apply le_of_mul_le_mul_right _ hr
    linarith only [mul_le_mul_of_nonneg_right ha hr.le,mul_le_mul_of_nonneg_right hb hh,hg,
      (mul_le_of_le_one_right (step_pos L).le hr').trans hs, hh]
  simp only [gap,Prod.fst_zero,Prod.snd_zero] at hw
  constructor <;> linarith only [hw,recover z.1,recover z.2,
    step_nonneg z.1 (0:ZMod L),step_nonneg z.2 (0:ZMod L)]

end Shear
end Moat
