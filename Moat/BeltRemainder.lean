module

public import Moat.BeltMask

/-! # An exact sum of products for the part removed by the ratio cutoff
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


def skip (ε δ R : ℝ) (i j : Fin N) : ℝ :=
  if R*pay ε δ j < pay ε δ i then 1 else 0

def small (ε δ β R : ℝ) (i : Fin N) (q : Site L) :=
  ∑ j, skip ε δ R i j * slot ε δ β j q

def tail (N : ℕ) (ε δ β R : ℝ) (k q : Site L) :=
  ∑ i : Fin N, slot ε δ β i k * small ε δ β R i q

theorem partition (he : 0 < ε) (hd : 0 < δ) (hr : 1 ≤ R) (i j : Fin N) :
    links ε δ R i j + skip ε δ R i j + skip ε δ R j i = 1 := by
  have hi := le_mul_of_one_le_left (positive he hd i).le hr
  have hj := le_mul_of_one_le_left (positive he hd j).le hr
  unfold links skip
  split_ifs <;> norm_num
  all_goals grind

theorem split (he : 0 < ε) (hd : 0 < δ) (hr : 1 ≤ R)
    (N : ℕ) (β : ℝ) (k q : Site L) :
    mask N ε δ β R k q + tail N ε δ β R k q + tail N ε δ β R q k =
      total N ε δ β k * total N ε δ β q := by
  simp only [mask,Orbit.cover,tail,small,total,sum_mul,mul_sum]
  conv => lhs;rhs;rw [sum_comm]
  conv => rhs;rw [sum_comm]
  rw [←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [←sum_add_distrib,←sum_add_distrib]
  exact sum_congr rfl fun j _ => by
    linear_combination slot ε δ β i k * slot ε δ β j q * partition he hd hr i j

theorem small_good (he : 0 < ε) (hd : 0 < δ) (hd' : δ ≤ 1/20)
    (β R : ℝ) (i : Fin N) (q : Site L) :
    0 ≤ small ε δ β R i q ∧ small ε δ β R i q ≤ 1 := by
  constructor
  · apply sum_nonneg
    exact fun j _ => mul_nonneg (by rw [skip];split <;> norm_num) (nonneg he hd β j q)
  · refine le_trans ?_ (limited hd hd' N ε β q)
    exact sum_le_sum fun j _ => mul_le_of_le_one_left (nonneg he hd _ _ _)
      (by rw [skip];split <;> norm_num)

theorem small_live (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1/20)
    (hr : 1 ≤ R) (h : small ε δ β R i q ≠ 0) :
    height q < 3*pay ε δ i/R := by
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero h
  have hv := broad he he' hd hd' (right_ne_zero_of_mul hj)
  have ha := left_ne_zero_of_mul hj
  have hh := zero_lt_one.trans_le hr
  rw [lt_div_iff₀ hh,←mul_comm]
  rw [skip] at ha
  split at ha
  · rename_i hu
    linarith only [hu,mul_le_mul_of_nonneg_left hv hh.le]
  exact (ha rfl).elim

end Belt
end Moat
