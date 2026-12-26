module

public import Moat.Reproducer
public import Moat.NestedShift

/-! # Small translations with a buffer of at most four times their size
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Localized
open Moat.Dual Moat.Spectral

variable {L : ℕ} [NeZero L] {I J X A : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype A]


open Moat.Chords

omit [NeZero L] in
theorem widen (t : ℝ) :
    ∃ W : Finset (ZMod L), W.card ≤ 2*(segment L t).card ∧
      ∀ x ∈ segment L t, ∀ y ∈ segment L t, x+y ∈ W := by
  let a : ℕ := ⌊t*L/8⌋₊ + 1
  let S := segment L t
  let W := S ∪ S.image ((a:ZMod L) + ·)
  refine ⟨W, (card_union_le _ _).trans (by rw [two_mul];exact Nat.add_le_add_left card_image_le _), ?_⟩
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have hi' : i < a := mem_range.mp hi
  have hj' : j < a := mem_range.mp hj
  rw [←Nat.cast_add]
  by_cases h : i+j < a
  · exact mem_union_left _ (mem_image.mpr ⟨i+j,mem_range.mpr h,rfl⟩)
  refine mem_union_right _ (mem_image.mpr ⟨((i+j-a:ℕ):ZMod L),
    mem_image.mpr ⟨i+j-a,mem_range.mpr (by change i+j-a < a;omega),rfl⟩,?_⟩)
  rw [←Nat.cast_add,show a+(i+j-a) = i+j by omega]

def Padded (t : ℝ) (Z : Finset (Site L)) := Sized t Z ∧ ∃ Y, Buffer Z Y

variable {t : ℝ}

theorem padded_exists (ht : 0 < t) (ht' : t ≤ 12) :
    ∃ Z : Finset (Site L), Padded t Z := by
  let s := min t 1
  have hs : 0 < s := by unfold s;positivity
  obtain ⟨ha,hb⟩ := segment_size (L:=L) hs (min_le_right t 1)
  let Z := segment L s ×ˢ segment L s
  have hv := volume_pos L
  have hz : (s^2*volume L)/64 ≤ (Z.card:ℝ) := by
    rw [show (s^2*volume L)/64 = (s*L/8)^2 by unfold volume;ring]
    simpa only [Z,card_product,Nat.cast_mul,Nat.cast_pow,←sq] using pow_le_pow_left₀ (by positivity) ha 2
  have hp : 0 < (Z.card:ℝ) := lt_of_lt_of_le (by positivity) hz
  obtain ⟨W,hw,hw'⟩ := widen (L:=L) s
  refine ⟨Z,⟨hp,fun z he => ⟨(hb _ (mem_product.mp he).1).trans (min_le_left ..),
    (hb _ (mem_product.mp he).2).trans (min_le_left ..)⟩,?_⟩, W ×ˢ W,hp,?_,?_⟩
  · refine le_trans (b:=8/s) ?_ ?_
    · rw [sqrt_le_iff,div_pow,div_le_div_iff₀ hp (by positivity)]
      exact ⟨by positivity,by linarith only [hz]⟩
    rw [div_le_div_iff₀ hs ht]
    unfold s
    rw [min_def]
    split <;> linarith
  · unfold Z
    rw [card_product,card_product]
    exact_mod_cast (Nat.mul_le_mul hw hw).trans_eq (by ring)
  · intro u hu v hv
    exact mem_product.mpr ⟨hw' _ (mem_product.mp hu).1 _ (mem_product.mp hv).1,
      hw' _ (mem_product.mp hu).2 _ (mem_product.mp hv).2⟩

end Localized
end Moat
