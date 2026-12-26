module

public import Moat.ShearTurn

/-! # Uniform transverse bound on the two ends of either axis, including displacements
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

open Ascent
variable {w C : ℝ}


def Arc (α η δ : ℝ) (o : Bool) (P k l : Site L) :=
  height k ≤ η*δ ∧ height l ≤ η*δ ∧ gap P (k+l) ≤ η*δ ∧
  jac o k ≤ η ∧ |Chords.c (turn o k).1| ≤ η ∧ α ≤ jac o l

theorem transverse (hα : 0 < α) (hC : 1 < C) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ w : ℝ in atTop, ∀ x, Zone x w → ∀ L [NeZero L],
      step L ≤ η * Ascent.inner x w → ∀ o, ∀ P k l : Site L,
      Arc α η (Ascent.inner x w) o P k l →
      pairSum (Ascent.inner x w) P ≤ C*w^4 / (2*π * jac o l) := by
  obtain ⟨η,hη,hu⟩ := uniform hα hC
  refine ⟨η/4,by positivity,?_⟩
  filter_upwards [hu] with w hw x hx L inst hs o P k l h
  obtain ⟨hk,hl,hg,hk',hc,hj⟩ := h
  have ha := mul_pos hη (inner_pos hx)
  have hb : η * Ascent.inner x w ≤ η :=
    mul_le_of_le_one_right hη.le (hx.square (by decide : 22 ≤ 100))
  have hv : gap (P-l) k ≤ 2 * gap P (k+l) := by
    simpa only [←sub_eq_add_neg,add_sub_cancel_right] using gap_shift P (k+l) (-l)
  rw [←turn_sum _ o,show turn o P = turn o (P-l) + turn o l by
    rw [←turn_add,sub_add_cancel]]
  refine hw x hx L (by linarith only [hs,ha]) _ _ ?_ ?_ ?_ ?_ hj
  · rw [turn_height]
    linarith only [change_g (P-l) k,hv,hg,hk,ha]
  · rw [turn_height]
    linarith only [hl,ha]
  · change jac o (P-l) ≤ _
    linarith only [(perturb o k (P-l)).1,hv,hg,hk',hb,hη]
  · linarith only [(perturb o k (P-l)).2,hv,hg,hc,hb,hη]

end Shear
end Moat
