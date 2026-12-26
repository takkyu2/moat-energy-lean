module

public import Moat.FarSplitResult

/-! # Counting the two axes of a parabolic rectangle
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
def axis (L : ℕ) [NeZero L] (r : ℝ) := univ.filter fun i : ZMod L => |angle i| ≤ r

def rect (L : ℕ) [NeZero L] (r : ℝ) := axis L (r^2) ×ˢ axis L r

theorem count (hr : 0 < r) (hu : r ≤ 1) : r*L/8 ≤ ((axis L r).card:ℝ) := by
  let n := ⌊r*L/8⌋₊
  have hl : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  have he (m : ℕ) (hm : m ∈ range (n+1)) : (m:ℝ) ≤ r*L/8 := by
    have ht : m ≤ n := Nat.le_of_lt_succ (mem_range.mp hm)
    exact (Nat.cast_le.mpr ht).trans (Nat.floor_le (by positivity))
  have hv (m : ℕ) (hm : m ∈ range (n+1)) : (m : ZMod L).val = m := by
    have hs : (m:ℝ) < L := by
      linarith only [he m hm,hl,mul_le_of_le_one_left hl.le hu]
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by exact_mod_cast hs)]
  have hc : (range (n+1)).card ≤ (axis L r).card := by
    refine card_le_card_of_injOn (fun m => (m:ZMod L)) (fun m hm => ?_)
      (fun i hi j hj hij => ?_)
    · refine mem_filter.mpr ⟨mem_univ _,?_⟩
      change |angle (m:ZMod L)| ≤ r
      rw [angle,hv m hm,abs_of_nonneg (by positivity),←mul_div_assoc,div_le_iff₀ hl]
      linarith only [he m hm,mul_le_mul_of_nonneg_right pi_lt_four.le (Nat.cast_nonneg (α:=ℝ) m)]
    have hx : (i:ZMod L) = (j:ZMod L) := hij
    rw [←hv i hi,←hv j hj,hx]
  rw [card_range] at hc
  have hx : r*L/8 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  exact hx.le.trans (by exact_mod_cast hc)

theorem rect_count (hr : 0 < r) (hu : r ≤ 1) :
    r^3*𝑽/64 ≤ ((rect L r).card:ℝ) := by
  rw [rect,card_product,Nat.cast_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul
    (count (L:=L) (sq_pos_of_pos hr) (pow_le_one₀ hr.le hu)) (count hr hu)
    (by positivity) (by positivity))
  unfold Moat.volume;ring

def law (Q : Site L) (r : ℝ) (k : Site L) : ℝ :=
  if k-Q ∈ rect L r then 1/(rect L r).card else 0

theorem law_pos (Q : Site L) (r : ℝ) (k : Site L) : 0 ≤ law Q r k := by
  unfold law;split <;> positivity

theorem law_live (hk : law Q r k ≠ 0) :
    |angle (k-Q).1| ≤ r^2 ∧ |angle (k-Q).2| ≤ r := by
  have he : k-Q ∈ rect L r := of_not_not (fun hh => hk (ite_eq_right hh))
  exact ⟨(mem_filter.mp (mem_product.mp he).1).2,(mem_filter.mp (mem_product.mp he).2).2⟩

end TipSplit
end Moat
