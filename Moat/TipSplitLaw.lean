module

public import Moat.TipSplitRect
public import Moat.TipSplitThird

/-! # A normalized probability and its two distinguished spectators
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace TipSplit
open FourLeg Chords SplitLeg
variable {L : ℕ} [NeZero L] {Q P k l p q u v : Site L} {e : Bool}
    {t a b Y w h H D K C ε r ρ β Z : ℝ} {T U : Duet.Kernel L} {A B : Array4 L ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
set_option exponentiation.threshold 5000
variable {i j : ZMod L}
local notation "𝑸" => FarSplit.pole L e
local notation "𝒓" => 𝑺+FarSplit.pole L e
theorem law_sum (hr : 0 < r) (hu : r ≤ 1) (Q : Site L) : ∑ k, law Q r k = 1 := by
  have hv := volume_pos L
  have he : 0 < ((rect L r).card:ℝ) := lt_of_lt_of_le (by positivity) (rect_count hr hu)
  have ht := Equiv.sum_comp (Equiv.subRight Q)
    (fun p => if p ∈ rect L r then (1:ℝ)/(rect L r).card else 0)
  refine ht.trans ?_
  rw [←sum_filter]
  simp [he.ne']

theorem law_sq (hr : 0 < r) (hu : r ≤ 1) (Q : Site L) :
    (∑ k, law Q r k^2) ≤ 64/(r^3*𝑽) := by
  have hv := volume_pos L
  apply Weave.prob_sq (law_pos Q r) (law_sum hr hu Q)
  intro k
  rw [law]
  split
  · exact (div_le_div_of_nonneg_left (by norm_num)
      (by positivity : 0 < r^3*𝑽/64) (rect_count hr hu)).trans_eq (by ring)
  positivity

def main (e : Bool) (r : ℝ) (U : Duet.Kernel L) (k _ p q : Site L) :=
  law (FarSplit.pole L e) r k * (last U p q/2)

theorem main_live (he : main e r U k l p q ≠ 0) :
    law 𝑸 r k ≠ 0 ∧ last U p q ≠ 0 := by
  rw [main] at he
  exact ⟨left_ne_zero_of_mul he,fun hh => he (by rw [hh,zero_div,mul_zero])⟩

theorem main_face (hr : 0 < r) (hu : r ≤ 1) :
    face 𝒓 (main e r U) = Slice.half (last U) := by
  funext p q
  rw [face_alt]
  simp only [main,←sum_mul,law_sum hr hu,one_mul,Slice.half]

end TipSplit
end Moat
