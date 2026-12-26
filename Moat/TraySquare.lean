module

public import Moat.TrayScalar
public import Moat.CloudSquare
public import Moat.Trio

/-! # Cardinalities and exact boundary rows of the discrete averaging square
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tray

open Moat.Skein Moat.Chords
variable {L : ℕ} [NeZero L] {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
    {x y z u : Index L} {n : ℕ} {a b d t B C D σ : ℝ}
    {E F G : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G]
    {A : Index L → E} {R : Index L → F} {P : E → Prop} {Q : F → Prop}
local notation "𝑉" => volume L

variable {w : ℝ} {m : ℕ} {Z : Finset (Site L)} {v k : Site L}
    {W : Site L → I → ℝ} {ρ : Index L → Site L}

def side (L : ℕ) (w : ℝ) := ⌊w/4*L/8⌋₊+1

def square (L m : ℕ) := (range m).image (Nat.cast : ℕ → ZMod L)

theorem box_eq (L : ℕ) (w : ℝ) :
    Cloud.part L w = square L (side L w) ×ˢ square L (side L w) := rfl

theorem side_pos (L : ℕ) (w : ℝ) : 0 < (side L w:ℝ) := by unfold side;positivity

theorem side_le (hw : 0 < w) (hw' : w ≤ 1) : side L w ≤ L := by
  have h := Nat.floor_le (show 0 ≤ w/4*L/8 by positivity)
  have hp : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hh : (⌊w/4*L/8⌋₊:ℝ) < L := by nlinarith only [hp,h,hw']
  exact Nat.succ_le_of_lt (by exact_mod_cast hh)

theorem side_large (hw : 0 < w) (hd : 64 ≤ d*(w*L)) : 2 ≤ d*side L w := by
  have hh : 0 < d := pos_of_mul_pos_left (by linarith only [hd] : 0 < d*(w*L)) (by positivity)
  have he := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (w/4*L/8)).le hh.le
  rw [side,Nat.cast_add,Nat.cast_one]
  linarith only [he,hd]

theorem square_inj (hm : m ≤ L) :
    Set.InjOn (Nat.cast : ℕ → ZMod L) ↑(range m) := by
  intro i hi j hj hij
  simpa only [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le hm),
    ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le hm)] using congrArg ZMod.val hij

theorem square_card (hm : m ≤ L) : (square L m).card = m := by
  rw [square,card_image_of_injOn (square_inj hm),card_range]

theorem edge (hm : m ≤ L) (f : ZMod L → ℝ) :
    (∑ j ∈ square L m, (f j - f (j-1))) = f ((m:ZMod L)-1) - f (-1) := by
  rw [square,sum_image (square_inj hm)]
  simpa only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,Nat.cast_zero,zero_sub] using
    sum_range_sub (fun i : ℕ => f ((i:ZMod L)-1)) m

theorem edge_x (hm : m ≤ L) (f : Site L → ℝ) :
    (∑ z ∈ square L m ×ˢ square L m, (f z-f (z-ex L))) =
      ∑ j ∈ square L m, (f ((m:ZMod L)-1,j)-f (-1,j)) := by
  rw [sum_product,sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have he (i : ZMod L) : (i,j)-ex L = (i-1,j) := by ext <;> simp [ex]
  simp_rw [he]
  exact edge hm (fun i => f (i,j))

theorem edge_y (hm : m ≤ L) (f : Site L → ℝ) :
    (∑ z ∈ square L m ×ˢ square L m, (f z-f (z-ey L))) =
      ∑ j ∈ square L m, (f (j,(m:ZMod L)-1)-f (j,-1)) := by
  rw [sum_product]
  refine sum_congr rfl fun j _ => ?_
  have he (i : ZMod L) : (j,i)-ey L = (j,i-1) := by ext <;> simp [ey]
  simp_rw [he]
  exact edge hm (fun i => f (j,i))

end Tray
end Moat
