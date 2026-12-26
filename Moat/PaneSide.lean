module

public import Moat.PaneJump

/-! # Only two strips can be lost by a unit translation of the symmetric window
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


def last (L : ℕ) (r : ℝ) : ZMod L := (⌊r*L/8⌋₊ : ℕ)

omit [NeZero L] in
theorem plus {x : ZMod L} (h : x ∈ segment L r) (he : x+1 ∉ segment L r) :
    x = last L r := by
  obtain ⟨n,hn,rfl⟩ := mem_image.mp h
  by_contra hx
  have hm : n ≠ ⌊r*L/8⌋₊ := fun h => hx (by rw [h];rfl)
  exact he (mem_image.mpr ⟨n+1,mem_range.mpr (by have := mem_range.mp hn;omega),Nat.cast_add_one _⟩)

omit [NeZero L] in
theorem minus {x : ZMod L} (h : x ∈ segment L r) (he : x-1 ∉ segment L r) :
    x = 0 := by
  obtain ⟨n,hn,rfl⟩ := mem_image.mp h
  cases n with
  | zero => simp
  | succ n =>
    exact False.elim (he (mem_image.mpr ⟨n,mem_range.mpr (by have := mem_range.mp hn;omega),
      by simp⟩))

omit [NeZero L] in
theorem edge_shift (v : Site L) (p : ZMod L → Site L)
    (ha : ∀ z ∈ part L r, z+v ∉ part L r → z ∈ (segment L (r/4)).image p)
    (g : ZMod L → Site L)
    (hb : ∀ z ∈ part L r, z-v ∉ part L r → -z ∈ (segment L (r/4)).image g) :
    (pieces L r \ times (pieces L r) v).card ≤ 2*(segment L (r/4)).card := by
  let S := segment L (r/4)
  have hx : pieces L r \ times (pieces L r) v ⊆ S.image p ∪ S.image g := by
    intro z hz
    obtain ⟨hh,he⟩ := mem_sdiff.mp hz
    rw [mem_times] at he
    rcases mem_union.mp hh with ht|ht
    · exact mem_union_left _ (ha z ht (fun h => he (mem_union_left _ h)))
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
    refine mem_union_right _ (hb k hk ?_)
    intro h
    exact he (mem_union_right _ (mem_image.mpr ⟨k-v,h,by abel⟩))
  exact (card_le_card hx).trans ((card_union_le ..).trans ((Nat.add_le_add
    card_image_le card_image_le).trans_eq (two_mul _).symm))

omit [NeZero L] in
theorem x_side (L : ℕ) (r : ℝ) :
    (pieces L r \ times (pieces L r) (ex L)).card ≤ 2*(segment L (r/4)).card := by
  refine edge_shift _ (fun y => (last L (r/4),y)) ?_ (fun y => (0,-y)) ?_
  · rintro ⟨x,y⟩ hz he
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    have hx := plus ha (fun h => he (by simpa [part,ex] using And.intro h hb))
    exact mem_image.mpr ⟨y,hb,Prod.ext hx.symm rfl⟩
  rintro ⟨x,y⟩ hz he
  obtain ⟨ha,hb⟩ := mem_product.mp hz
  have hx := minus ha (fun h => he (by simpa [part,ex] using And.intro h hb))
  exact mem_image.mpr ⟨y,hb,by simpa using congrArg (fun x : ZMod L => (-x,-y)) hx.symm⟩

omit [NeZero L] in
theorem y_side (L : ℕ) (r : ℝ) :
    (pieces L r \ times (pieces L r) (ey L)).card ≤ 2*(segment L (r/4)).card := by
  refine edge_shift _ (fun x => (x,last L (r/4))) ?_ (fun x => (-x,0)) ?_
  · rintro ⟨x,y⟩ hz he
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    have hy := plus hb (fun h => he (by simpa [part,ey] using And.intro ha h))
    exact mem_image.mpr ⟨x,ha,Prod.ext rfl hy.symm⟩
  rintro ⟨x,y⟩ hz he
  obtain ⟨ha,hb⟩ := mem_product.mp hz
  have hy := minus hb (fun h => he (by simpa [part,ey] using And.intro ha h))
  exact mem_image.mpr ⟨x,ha,by simpa using congrArg (fun y : ZMod L => (-x,-y)) hy.symm⟩

theorem jump (hr : 0 < r) (hr' : r ≤ 1/20)
    (h : (pieces L r \ times (pieces L r) v).card ≤ 2*(segment L (r/4)).card) :
    Jump (pieces L r) v (128/(r*L)) := by
  have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hh := (segment_size (L:=L) (by positivity : 0 < r/4) (by linarith)).1
  have hc : ((segment L (r/4)).card:ℝ)^2 ≤ (pieces L r).card := by
    rw [←Nat.cast_pow,sq,←card_product]
    exact Nat.cast_le.mpr (card_le_card (subset_union_left (s₂:=(part L r).image Neg.neg)))
  rw [Jump,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have h₀ := (Nat.cast_le (α:=ℝ)).mpr h
  push_cast at h₀
  linarith only [hc,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (segment L (r/4)).card),
    mul_le_mul_of_nonneg_right h₀ (show 0 ≤ r*L by positivity)]

end Pane
end Moat
