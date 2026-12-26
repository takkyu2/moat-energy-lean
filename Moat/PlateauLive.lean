module

public import Moat.PlateauWindow

/-! # Support and sparsity for the two lists and the scalar filter
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Plateau
open Moat.Chords Moat.Cloud Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
variable {Z Y W : Finset (Site L)} {s ε b : ℝ} {n : ℕ}
local notation "𝒴" => disk L r
local notation "𝒲" => disk L (r+16*s)

theorem front_live (h : Window s r ε Z) (hk : front Z 𝒴 q k ≠ 0) :
    gap (k-q) 0 ≤ r+16*s ∧ gap k q ≤ 2*(r+16*s) := by
  rw [front,div_eq_mul_inv] at hk
  have hi := zone h.frame 4 (left_ne_zero_of_mul hk)
  push_cast at hi
  have he := gap_shift (k-q) 0 q
  rw [sub_add_cancel,zero_add] at he
  constructor <;> linarith only [hi,he,h.frame.1]

theorem back_live (hk : back 𝒴 𝒲 q k ≠ 0) :
    gap (k+q) 0 ≤ r+16*s ∧ gap k (-q) ≤ 2*(r+16*s) := by
  have hx : k+q ∈ 𝒲 := by_contra fun hn => hk (by simp [back,Cloud.base,hn])
  have he := gap_shift (k+q) 0 (-q)
  rw [add_neg_cancel_right,zero_add] at he
  exact ⟨(mem_filter.mp hx).2,he.trans (by gcongr; exact (mem_filter.mp hx).2)⟩

theorem thin (h : Window s r ε Z) (k : Site L) :
    Patchwork.Sparse (2*(𝒴).card) (fun q => front Z 𝒴 q k) := by
  have hh : (univ.filter fun q => front Z 𝒴 q k ≠ 0).image (fun q => k-q) ⊆ 𝒲 := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _,(front_live h (mem_filter.mp hq).2).1⟩
  have he := card_le_card hh
  rw [card_image_of_injective _ (show Function.Injective (fun q => k-q) from (Equiv.subLeft k).injective)] at he
  exact (Nat.cast_le.mpr he).trans (h.rel.trans (mul_le_mul_of_nonneg_right
    (by linarith only [h.small]) (Nat.cast_nonneg _)))

theorem values (h : Window s r ε Z) :
    Across.UnitMask (gate Z 𝒴 𝒲) ∧
    (∀ k, gap k 0 ≤ 4*s → gate Z 𝒴 𝒲 k = 1) ∧
    (∀ k, 3*(r+16*s) < gap k 0 → gate Z 𝒴 𝒲 k = 0) := by
  refine ⟨soften_unit _ (avg_unit _ (base_unit _)) _,fun k hk => interior h 4 ?_,fun k hk => ?_⟩
  · norm_num;linarith
  by_contra hn
  rw [←add_zero k,split_exact] at hn
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hn
  have ha := (front_live h (left_ne_zero_of_mul hi)).1
  have hb := (back_live (right_ne_zero_of_mul hi)).1
  rw [zero_add] at hb
  linarith only [ha,hb,gap_tri k (k-i) 0,gap_comm k (k-i),gap_back k i,hk]

end Plateau
end Moat
