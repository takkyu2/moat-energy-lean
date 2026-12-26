module

public import Moat.PaneBeam

/-! # Only the constant coefficient needs a cancellation estimate
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Pane
open Moat.Chords Moat.Cloud Moat.Across Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {k l q v z : Site L}
    {Z Y : Finset (Site L)} {r d t A B : ℝ} {f g : Site L → ℝ}


open Moat.Track
variable {H : ℕ} {u : ℝ} {P i : Site L} {x y : Ix H}


omit [NeZero L] in
theorem regular_size (hh : Track.Grid L H u) (hr : 0 < r) (hu : 0 < u) (hur : u ≤ r)
    (hf : Regular r f) (hx : x.2 = true ∨ y.2 = true) (k : Site L) :
    |Track.diff k x y f| ≤ 1000000*u/r := by
  have hH := hh.2.2.1
  by_cases hl : L = 0
  · have hh' := hh.small
    have hh₀ := hh.pos
    omega
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hl)
  have ha : (H:ℝ)*(1000/(r*L)) ≤ 1000000*u/r := by
    field_simp
    linarith only [hH,show 0 < u*L by positivity]
  rcases x with ⟨a,_|_⟩ <;> rcases y with ⟨b,_|_⟩
  · simp at hx
  · let q := k+((0:ZMod L),(b.val:ZMod L))
    have he : k+((0:ZMod L),(b.val:ZMod L)+1) = q+ey L := by simp [q,ey,add_assoc]
    simp only [Track.diff,Track.delta,Bool.false_eq_true,ite_false,ite_true,Nat.cast_zero,
      Nat.cast_add,Nat.cast_one,he,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) H)]
    exact (mul_le_mul_of_nonneg_left (hf.2.1 q) (Nat.cast_nonneg _)).trans ha
  · let q := k+((a.val:ZMod L),(0:ZMod L))
    have he : k+((a.val:ZMod L)+1,(0:ZMod L)) = q+ex L := by simp [q,ex,add_assoc]
    simp only [Track.diff,Track.delta,Bool.false_eq_true,ite_false,ite_true,Nat.cast_zero,
      Nat.cast_add,Nat.cast_one,he,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) H)]
    exact (mul_le_mul_of_nonneg_left (hf.1 q) (Nat.cast_nonneg _)).trans ha
  let q := k+((a.val:ZMod L),(b.val:ZMod L))
  have hx : k+((a.val:ZMod L)+1,(b.val:ZMod L)) = q+ex L := by ext <;> simp [q,ex,add_assoc]
  have hy : k+((a.val:ZMod L),(b.val:ZMod L)+1) = q+ey L := by ext <;> simp [q,ey,add_assoc]
  have hxy : k+((a.val:ZMod L)+1,(b.val:ZMod L)+1) = q+ex L+ey L := by
    ext <;> simp [q,ex,ey,add_assoc]
  simp only [Track.diff,Track.delta,ite_true,Nat.cast_add,Nat.cast_one,hx,hy,hxy,←mul_sub,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) H)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hf.2.2 q) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans ?_
  field_simp
  linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) hH 2,
    mul_le_mul_of_nonneg_right hur (show 0 ≤ u*(L:ℝ)^2 by positivity),sq_nonneg ((H:ℝ))]

omit [NeZero L] in
theorem diff_linear (k : Site L) (x y : Ix H) (f g : Site L → ℝ) (a : ℝ) :
    Track.diff k x y (fun q => f q + g q - a) =
      Track.diff k x y f + Track.diff k x y g - (if x.2 || y.2 then 0 else a) := by
  rcases x with ⟨i,_|_⟩ <;> rcases y with ⟨j,_|_⟩ <;>
    simp only [Track.diff,Track.delta,Bool.false_eq_true,ite_true,ite_false,Bool.or_false,Bool.or_true] <;> ring

omit [NeZero L] in
theorem diff_const (k : Site L) (x y : Ix H)
    (hx : x.2 = false) (hy : y.2 = false) (f : Site L → ℝ) :
    Track.diff k x y f = f k := by
  simp [Track.diff,Track.delta,hx,hy,show ((0,0):Site L) = 0 by rfl]

end Pane
end Moat
