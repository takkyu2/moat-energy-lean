module

public import Moat.PrismDrift

/-! # Discrete slanted rectangles with a fourfold additive buffer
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

def shift (L : ℕ) (u : ℝ) (z : ℕ × ℕ) : Site L :=
  ((z.1 : ZMod L) + 2*z.2 - (⌊u*z.2⌋₊:ℕ),z.2)

def box (L : ℕ) (u : ℝ) (m n : ℕ) :=
  (range m ×ˢ range n).image (shift L u)

omit [NeZero L] in
theorem shift_inj (u : ℝ) (hm : m ≤ L) (hn : n ≤ L) :
    Set.InjOn (shift L u) ↑(range m ×ˢ range n) := by
  rintro ⟨x,y⟩ h ⟨x',y'⟩ h' he
  simp only [mem_coe,mem_product,mem_range] at h h'
  have hy : y = y' := by
    have hh := congrArg ZMod.val (congrArg Prod.snd he)
    simpa only [shift,ZMod.val_natCast_of_lt (h.2.trans_le hn),
      ZMod.val_natCast_of_lt (h'.2.trans_le hn)] using hh
  subst y'
  have hx : (x:ZMod L) = x' := by simpa [shift] using congrArg Prod.fst he
  have hh := congrArg ZMod.val hx
  rw [ZMod.val_natCast_of_lt (h.1.trans_le hm),ZMod.val_natCast_of_lt (h'.1.trans_le hm)] at hh
  rw [hh]

omit [NeZero L] in
theorem size (u : ℝ) (hm : m ≤ L) (hn : n ≤ L) :
    (box L u m n).card = m*n := by
  rw [box,card_image_of_injOn (shift_inj u hm hn),card_product,card_range,card_range]

theorem carry (hu : 0 ≤ u) (y w : ℕ) :
    ⌊u*y⌋₊ + ⌊u*w⌋₊ ≤ ⌊u*(y+w:ℕ)⌋₊ ∧
    ⌊u*(y+w:ℕ)⌋₊ ≤ ⌊u*y⌋₊ + ⌊u*w⌋₊ + 1 := by
  have ha := Nat.floor_le (show 0 ≤ u*y by positivity)
  have hb := Nat.floor_le (show 0 ≤ u*w by positivity)
  constructor
  · apply Nat.le_floor
    push_cast
    linarith
  rw [←Nat.lt_succ_iff,Nat.floor_lt (by positivity)]
  push_cast
  linarith only [Nat.lt_floor_add_one (u*y),Nat.lt_floor_add_one (u*w)]

omit [NeZero L] in
theorem addition (hu : 0 ≤ u) {k l : Site L} (hk : k ∈ box L u m n)
    (hl : l ∈ box L u m n) : k+l ∈ box L u (2*m) (2*n) := by
  obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp hk
  obtain ⟨⟨v,w⟩,hv,rfl⟩ := mem_image.mp hl
  simp only [mem_product,mem_range] at hx hv
  obtain ⟨ha,hb⟩ := carry hu y w
  let i := x+v+⌊u*(y+w:ℕ)⌋₊-(⌊u*y⌋₊ + ⌊u*w⌋₊)
  have hi : i+⌊u*y⌋₊ + ⌊u*w⌋₊ = x+v+⌊u*(y+w:ℕ)⌋₊ := by unfold i;omega
  refine mem_image.mpr ⟨(i,y+w),mem_product.mpr ⟨mem_range.mpr (by unfold i;omega),
    mem_range.mpr (by omega)⟩,?_⟩
  have hh := congrArg (Nat.cast (R:=ZMod L)) hi
  push_cast only [Nat.cast_add] at hh
  ext
  · simp only [shift,Prod.fst_add,Nat.cast_add]
    linear_combination hh
  simp [shift]

omit [NeZero L] in
theorem buffer (hu : 0 ≤ u) (hm : m ≤ L) (hn : n ≤ L) (hx : 0 < m) (hy : 0 < n) :
    Buffer (box L u m n) (box L u (2*m) (2*n)) := by
  refine ⟨by rw [size u hm hn];positivity,?_,fun _ hk _ hl => addition hu hk hl⟩
  rw [size u hm hn]
  refine (Nat.cast_le.mpr card_image_le).trans ?_
  rw [card_product,card_range,card_range]
  push_cast
  exact le_of_eq (by ring)

end Slant
end Moat
