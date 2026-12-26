module

public import Moat.SlantScale

/-! # The floor error costs just one horizontal lattice step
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
open Moat.Atlas
variable {i j : ZMod L} {x y : ℝ}

theorem axes (hm : FitsWidth L r m) (hn : FitsWidth L a n) (hu : 0 ≤ u) (hu' : u ≤ 4)
    (hz : z ∈ box L u m n) :
    ∃ x y : ℝ, Turn z.1 x ∧ Turn z.2 y ∧
      |x+(u-2)*y| ≤ r/10^8 ∧ |y| ≤ a/10^8 := by
  obtain ⟨⟨v,w⟩,hw,rfl⟩ := mem_image.mp hz
  simp only [mem_product,mem_range] at hw
  let f := ⌊u*w⌋₊
  have hf : (f:ℝ) ≤ u*w := Nat.floor_le (by positivity)
  have hh : u*w < (f:ℝ)+1 := Nat.lt_floor_add_one _
  have hv : v+2*w < L := by have := hm.room;have := hn.room;omega
  have hw' : w < L := hw.2.trans_le hn.le
  have hf' : f < L := by
    have h : f ≤ 4*w := by
      exact_mod_cast hf.trans (mul_le_mul_of_nonneg_right hu' (Nat.cast_nonneg _))
    have := hn.room
    omega
  have hs := step_pos L
  refine ⟨step L*(v+2*(w:ℝ))-step L*f,step L*w,?_,turn_nat hw',?_,?_⟩
  · simpa only [shift,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
      (turn_nat hv).sub (turn_nat hf')
  · have hv' : (v:ℝ) ≤ m := by exact_mod_cast hw.1.le
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm.count
    rw [abs_le]
    constructor <;> linarith only [hm.angle_le,hs,hm.pos,mul_le_mul_of_nonneg_left hf hs.le,
      mul_lt_mul_of_pos_left hh hs,mul_le_mul_of_nonneg_left hv' hs.le,
      mul_le_mul_of_nonneg_left hm' hs.le,mul_nonneg hs.le (Nat.cast_nonneg (α:=ℝ) v)]
  rw [abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hw.2.le : (w:ℝ) ≤ n) hs.le).trans
    (by linarith only [hn.angle_le,hn.pos])

end Slant
end Moat
