module

public import Moat.Mask

/-! # Cardinality of admissible small translations in momentum space
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Chords

variable {L : ℕ} [NeZero L]

variable {t : ℝ}

def segment (L : ℕ) (t : ℝ) : Finset (ZMod L) :=
  (range (⌊t*L/8⌋₊+1)).image Nat.cast

theorem segment_size (ht : 0 < t) (ht' : t ≤ 1) :
    t*L/8 ≤ ((segment L t).card:ℝ) ∧ ∀ z ∈ segment L t, |angle z| ≤ t := by
  have hp : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hq : 0 ≤ t*L/8 := by positivity
  have hh (i : ℕ) (hi : i ∈ range (⌊t*L/8⌋₊+1)) : i < L := by
    have he : (i:ℝ) ≤ t*L/8 :=
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hi))).trans (Nat.floor_le hq)
    have : (i:ℝ) < L := by nlinarith only [hp,he,ht']
    exact_mod_cast this
  constructor
  · have hm : Set.InjOn (Nat.cast : ℕ → ZMod L) ↑(range (⌊t*L/8⌋₊+1)) := by
      intro i hi j hj he
      simpa only [ZMod.val_natCast_of_lt (hh i hi),ZMod.val_natCast_of_lt (hh j hj)]
        using congrArg ZMod.val he
    rw [segment,card_image_of_injOn hm,card_range,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  rw [abs_of_nonneg (angle_bounds _).1,angle,ZMod.val_natCast_of_lt (hh i hi),
    ←mul_div_assoc,div_le_iff₀ hp]
  have he := (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hi))).trans (Nat.floor_le hq)
  linarith only [he,mul_le_mul_of_nonneg_right pi_le_four (Nat.cast_nonneg (α := ℝ) i)]

theorem shift_box (ht : 0 < t) (ht' : t ≤ 1) (hL : 1 ≤ t*L) :
    ∃ Z : Finset (Site L), 0 < (Z.card:ℝ) ∧ (∀ z ∈ Z, Tiny t z) ∧
      √(volume L/Z.card) ≤ 8/t ∧ √(((shell L (3*t)).card:ℝ)/Z.card) ≤ 40/√t := by
  obtain ⟨ha,hb⟩ := segment_size (L := L) ht ht'
  let Z := segment L t ×ˢ segment L t
  have hv := volume_pos L
  have hz : (t^2*volume L)/64 ≤ (Z.card:ℝ) := by
    rw [show (t^2*volume L)/64 = (t*L/8)^2 by unfold volume;ring]
    simpa only [Z,card_product,Nat.cast_mul,Nat.cast_pow,←sq] using pow_le_pow_left₀ (by positivity) ha 2
  have hp : 0 < (Z.card:ℝ) := lt_of_lt_of_le (by positivity) hz
  refine ⟨Z,hp,?_,?_,?_⟩
  · intro z h
    exact ⟨hb z.1 (mem_product.mp h).1,hb z.2 (mem_product.mp h).2⟩
  · rw [sqrt_le_iff,div_pow,div_le_div_iff₀ hp (by positivity)]
    exact ⟨by positivity,by linarith only [hz]⟩
  · rw [sqrt_le_iff,div_pow,sq_sqrt ht.le,div_le_div_iff₀ hp ht]
    refine ⟨by positivity,?_⟩
    have he := shell_card (by positivity : 0 ≤ 3*t) (by linarith : 1 ≤ 3*t*L)
    linarith only [mul_le_mul_of_nonneg_right he ht.le,hz,hp]

end Chords
end Moat
