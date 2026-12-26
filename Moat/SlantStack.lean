module

public import Moat.SlantBox

/-! # Expanding a slanted rectangle by horizontal translations
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Slant

open Moat.Chords Moat.Side Moat.Window Moat.Spectral Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {k l q P : Site L} {t σ d u v D p : ℝ}
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R B : Finset (Site L)}
    {a b e r h : ℝ}
local notation "𝑉" => volume L
variable {m n : ℕ} {z : Site L}

def offset (L m i : ℕ) : Site L := (↑(i*m),0)
def cross (L m : ℕ) := (range 4).image (offset L m)

omit [NeZero L] in
theorem offset_inj (hm : 0 < m) (hL : 4*m ≤ L) :
    Set.InjOn (offset L m) ↑(range 4) := by
  intro i hi j hj he
  have hh := congrArg ZMod.val (congrArg Prod.fst he)
  have hi' := (Nat.mul_lt_mul_of_pos_right (mem_range.mp hi) hm).trans_le hL
  have hj' := (Nat.mul_lt_mul_of_pos_right (mem_range.mp hj) hm).trans_le hL
  simp only [offset,ZMod.val_natCast_of_lt hi',ZMod.val_natCast_of_lt hj'] at hh
  exact Nat.eq_of_mul_eq_mul_right hm hh

omit [NeZero L] in
theorem cross_card (hm : 0 < m) (hL : 4*m ≤ L) : (cross L m).card = 4 := by
  rw [cross,card_image_of_injOn (offset_inj hm hL),card_range]

omit [NeZero L] in
theorem box_sum (u : ℝ) (f : Site L → ℝ) (hm : m ≤ L) (hn : n ≤ L) :
    ∑ z ∈ box L u m n, f z =
      ∑ x ∈ range m, ∑ y ∈ range n, f (shift L u (x,y)) := by
  rw [box,sum_image (shift_inj u hm hn),sum_product]

omit [NeZero L] in
theorem stack (u : ℝ) (f : Site L → ℝ) (hm : m ≤ L) (hn : n ≤ L)
    (j : ℕ) (hj : j*m ≤ L) :
    ∑ z ∈ box L u (j*m) n, f z =
      ∑ z ∈ box L u m n, ∑ i ∈ range j, f (z+offset L m i) := by
  induction j with
  | zero => simp [box]
  | succ j ih =>
    rw [Nat.succ_mul] at hj ⊢
    rw [box_sum u f hj hn,sum_range_add,←box_sum u f (show j*m ≤ L by omega) hn,
      ih (by omega)]
    simp_rw [sum_range_succ]
    rw [sum_add_distrib,add_right_inj,box_sum u _ hm hn]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
      congrArg f (by ext <;> simp [shift,offset]; ring)

variable {I J : Type}

omit [NeZero L] in
theorem expand (u : ℝ) (W : VectorMask L I J)
    (hm : 0 < m) (hL : 4*m ≤ L) (hn : n ≤ L) :
    smear (box L u (4*m) n) W = smear (box L u m n) (smear (cross L m) W) := by
  funext i j k q
  rw [smear_value,smear_value,stack u _ (by omega : m ≤ L) hn 4 hL]
  simp only [smear_value,size u hL hn,size u (show m ≤ L by omega) hn,
    cross,card_image_of_injOn (offset_inj hm hL),card_range,sum_image (offset_inj hm hL),←sum_div,add_assoc]
  push_cast
  ring

end Slant
end Moat
