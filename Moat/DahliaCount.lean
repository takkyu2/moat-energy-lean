module

public import Moat.AsterAxis

/-! # A one-dimensional inverse square sum with the sharp mesh dependence
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Dahlia
open Moat.Chords Moat.Shear Moat.Spectral Moat.Across Moat.Pane
variable {L N : ℕ} [NeZero L] {k z l q u v : Site L} {i j : ZMod L} {o : Bool}
    {e b θ t x y w a d r h D R : ℝ} {Z : Finset (Site L)} {ψ : Wave (Site L)}
local notation "𝑲" => Site L
local notation "𝑱" => Axial.Label L
local notation "𝑽" => volume L
set_option maxHeartbeats 700000
set_option exponentiation.threshold 6000

variable {S : Finset (Site L)} {α σ C : ℝ}
open Moat.Aster

def band (L : ℕ) [NeZero L] (b : ℝ) := univ.filter fun j : ZMod L => |s j| ≤ b

omit [NeZero L] in
theorem split (hi : |s i| ≤ b) : |c i-1| ≤ b^2 ∨ |c i-(-1)| ≤ b^2 := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at hs
  have hc := abs_le.mp (c_range i)
  rcases le_total 0 (c i) with hh|hh
  · left
    rw [abs_le]
    constructor <;> linarith only [hs,cs i,hc,sq_nonneg b,mul_nonneg hh (sub_nonneg.mpr hc.2)]
  right
  rw [abs_le]
  constructor <;> linarith only [hs,cs i,hc,sq_nonneg b,
    mul_nonpos_of_nonpos_of_nonneg hh (sub_nonneg.mpr hc.1)]

theorem count (hb : 0 < b) (hL : 1 ≤ b*L) : ((band L b).card:ℝ) ≤ 8*b*L := by
  have hh : band L b ⊆ Chords.cover L 1 (b^2) ∪ Chords.cover L (-1) (b^2) := by
    intro i hi
    rcases split (mem_filter.mp hi).2 with hu|hu
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hu⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hu⟩)
  refine (Nat.cast_le.mpr ((card_le_card hh).trans (card_union_le ..))).trans ?_
  rw [Nat.cast_add]
  have hu := add_le_add (cover_size (L:=L) 1 (b^2)) (cover_size (L:=L) (-1) (b^2))
  rw [sqrt_sq hb.le] at hu
  linarith only [hu,hL]

def line (w : ℝ) (j : ZMod L) := (max (w^2) (s j^2))⁻¹

omit [NeZero L] in
theorem line_min (hw : 0 < w) (j : ZMod L) : 0 < line w j :=
  inv_pos.mpr ((sq_pos_of_pos hw).trans_le (le_max_left _ _))

omit [NeZero L] in
theorem line_le (hw : 0 < w) (j : ZMod L) : line w j ≤ (w^2)⁻¹ :=
  inv_anti₀ (sq_pos_of_pos hw) (le_max_left ..)

theorem inc (hw : 0 < w) (j : ZMod L) :
    line w j ≤ line (2*w) j + if j ∈ band L (2*w) then (w^2)⁻¹ else 0 := by
  split
  · exact (line_le hw j).trans (le_add_of_nonneg_left (line_min (by positivity) j).le)
  next hn =>
    have h : 2*w ≤ |s j| := le_of_not_ge (fun he => hn (mem_filter.mpr ⟨mem_univ _,he⟩))
    have hu : (2*w)^2 ≤ s j^2 := (pow_le_pow_left₀ (by positivity) h 2).trans_eq (sq_abs _)
    rw [add_zero,line,line,max_eq_right (le_trans
      (pow_le_pow_left₀ hw.le (by linarith : w ≤ 2*w) 2) hu),max_eq_right hu]

end Dahlia
end Moat
