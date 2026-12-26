module

public import Moat.ShearAngle

/-! # Control of the two linear coordinates at an axis tip and a transverse partner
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


def linear (l z : Site L) := s l.1 * node z.1 + s l.2 * node z.2

theorem first_linear (k z : Site L) :
    |linear k z| ≤ height (k+z) + height k + node z.1 ^ 2 + node z.2 ^ 2 + 2*step L := by
  have h (u : Site L) := abs_le.mp (show |Chords.c u.1 + Chords.c u.2 - 1| ≤ height u from le_rfl)
  have h₁ := h (k+z)
  simp only [Prod.fst_add,Prod.snd_add] at h₁
  rw [linear,abs_le]
  constructor <;> linarith only [h k,h₁,abs_le.mp (add k.1 z.1),abs_le.mp (add k.2 z.2)]

theorem second_linear (l z : Site L) :
    |linear l z| ≤ height (l-z) + height l + node z.1 ^ 2 + node z.2 ^ 2 + 2*step L := by
  have h (u : Site L) := abs_le.mp (show |Chords.c u.1 + Chords.c u.2 - 1| ≤ height u from le_rfl)
  have h₁ := h (l-z)
  simp only [Prod.fst_sub,Prod.snd_sub] at h₁
  rw [linear,abs_le]
  constructor <;> linarith only [h l,h₁,abs_le.mp (sub l.1 z.1),abs_le.mp (sub l.2 z.2)]

omit [NeZero L] in
theorem first_tip (k z : Site L) :
    |node z.1| ≤ |linear k z| + |Chords.c k.1| * |node z.1| + |s k.2| * |node z.2| := by
  have hu : 1 ≤ |s k.1| + |Chords.c k.1| := by
    have he := cs k.1
    rw [←sq_abs (s k.1),←sq_abs (Chords.c k.1)] at he
    linarith only [he,mul_nonneg (abs_nonneg (s k.1)) (sub_nonneg.mpr (s_range k.1)),
      mul_nonneg (abs_nonneg (Chords.c k.1)) (sub_nonneg.mpr (c_range k.1))]
  have hv := mul_le_mul_of_nonneg_right hu (abs_nonneg (node z.1))
  rw [one_mul,add_mul,←abs_mul] at hv
  rw [linear,←abs_mul (s k.2)]
  linarith only [hv,abs_sub (s k.1*node z.1+s k.2*node z.2) (s k.2*node z.2),
    show |s k.1*node z.1+s k.2*node z.2-s k.2*node z.2| = |s k.1*node z.1| by rw [add_sub_cancel_right]]

end Shear
end Moat
