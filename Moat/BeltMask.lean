module

public import Moat.BeltSupport
public import Moat.OrbitBins

/-! # A symmetric restriction to comparable radial windows
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Belt
open Moat.Chords Moat.Ascent Moat.Trio
variable {L N : ℕ} [NeZero L] {i j : Fin N} {k q : Site L}
    {x z ε δ β R b C : ℝ}


def fee (ε δ : ℝ) (i : Fin N) := pay ε δ i

def links (ε δ R : ℝ) (i j : Fin N) : ℝ :=
  if pay ε δ j ≤ R*pay ε δ i ∧ pay ε δ i ≤ R*pay ε δ j then 1 else 0

def mask (N : ℕ) (ε δ β R : ℝ) :=
  Orbit.cover (links (N:=N) ε δ R) (slot (L:=L) ε δ β)

theorem symmetric (ε δ R : ℝ) (i j : Fin N) :
    links ε δ R i j = links ε δ R j i := by simp only [links,and_comm]

theorem links_good (ε δ R : ℝ) (i j : Fin N) :
    0 ≤ links ε δ R i j ∧ |links ε δ R i j| ≤ 1 := by
  rw [links]
  split <;> norm_num

theorem broad (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1/20)
    (hk : slot ε δ β i k ≠ 0) : height k ≤ 3 * pay ε δ i :=
  (active he hd hd' hk).2.1.trans (mul_le_mul_of_nonneg_right
    (by linarith only [he']) (positive he hd i).le)

theorem fee_min (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ) (hr : 1 ≤ R)
    (i : Fin N) : δ ≤ (3*R) * fee ε δ i :=
  (pay_min he he' hd i).trans
    (le_mul_of_one_le_left (positive he hd i).le (by linarith))

theorem own (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1/20)
    (hr : 1 ≤ R) (hk : slot ε δ β i k ≠ 0) :
    height k ≤ (3*R) * fee ε δ i :=
  (broad he he' hd hd' hk).trans (mul_le_mul_of_nonneg_right (by linarith)
    (positive he hd i).le)

theorem related (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1/20)
    (hi : links ε δ R i j ≠ 0) (hk : slot ε δ β j k ≠ 0) :
    height k ≤ (3*R) * fee ε δ i := by
  rw [links] at hi
  split at hi
  · rename_i h
    rw [fee,mul_assoc]
    exact (broad he he' hd hd' hk).trans (mul_le_mul_of_nonneg_left h.1 (by norm_num))
  exact (hi rfl).elim

theorem stop (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1/20)
    (hk : slot ε δ β i k ≠ 0) (hq : slot ε δ β j q ≠ 0)
    (ha : 3*height q ≤ R*height k) (hb : 3*height k ≤ R*height q) :
    links ε δ R i j = 1 := by
  have hh := high he he' hd hd' hk
  have hr := pos_of_mul_pos_left
    (lt_of_lt_of_le (by linarith only [hd,hh] : 0 < 3*height k) hb) (height_nonneg _)
  rw [links,ite_eq_left]
  constructor <;> linarith only [ha,hb,(active he hd hd' hk).1,(active he hd hd' hq).1,
    mul_le_mul_of_nonneg_left (broad he he' hd hd' hk) hr.le,
    mul_le_mul_of_nonneg_left (broad he he' hd hd' hq) hr.le]

end Belt
end Moat
