module

public import Moat.Patchwork
public import Moat.PaneDiff

/-! # Summable errors of the extension, independent of the number of components
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Patchwork
open Moat.Chords Moat.Shear Moat.Fringe
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
variable {F : Site L → Site L → J → ℝ} {i : J}
open Moat.Track
variable {H : ℕ} {f g : J → ℝ}

def Sparse (B : ℝ) (f : J → ℝ) :=
  ((univ.filter fun i => f i ≠ 0).card:ℝ) ≤ B

omit [NeZero L] in
theorem Sparse.sum (hf : Sparse A f) (hg : Sparse B g) : Sparse (A+B) (fun i => f i + g i) := by
  have h : (univ.filter fun i => f i+g i ≠ 0) ⊆
      (univ.filter fun i => f i ≠ 0) ∪ (univ.filter fun i => g i ≠ 0) := by
    intro i hi
    by_cases he : f i = 0
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by simpa [he] using (mem_filter.mp hi).2⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,he⟩)
  refine ((Nat.cast_le (α:=ℝ)).mpr ((card_le_card h).trans (card_union_le ..))).trans ?_
  rw [Nat.cast_add]
  exact add_le_add hf hg

omit [NeZero L] in
theorem Sparse.prod (hf : Sparse B f) (g : J → ℝ) : Sparse B (fun i => g i * f i) := by
  refine le_trans ((Nat.cast_le (α:=ℝ)).mpr (card_le_card ?_)) hf
  exact fun i h => mem_filter.mpr ⟨mem_univ _,right_ne_zero_of_mul (mem_filter.mp h).2⟩

omit [NeZero L] in
theorem Sparse.sub (hf : Sparse A f) (hg : Sparse B g) : Sparse (A+B) (fun i => f i - g i) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.sum (hg.prod (fun _ => -1))

omit [NeZero L] in
theorem Sparse.delta {F : ℕ → J → ℝ} (h : ∀ n, Sparse A (F n)) (x : Ix H) :
    Sparse (2*A) (fun i => Track.delta x (fun n => F n i)) := by
  unfold Track.delta
  by_cases he : x.2 = true
  · simp only [ite_eq_left he,two_mul]
    exact ((h _).sub (h _)).prod _
  simp only [ite_eq_right he,two_mul]
  exact (show Sparse A (F 0) from h 0).trans (le_add_of_nonneg_right
    ((Nat.cast_nonneg _).trans (h 0)))

omit [NeZero L] in
theorem Sparse.diff {F : Site L → J → ℝ} (hf : ∀ q, Sparse A (F q))
    (x y : Ix H) (k : Site L) :
    Sparse (4*A) (fun i => Track.diff k x y (fun q => F q i)) := by
  rw [show (4:ℝ)*A = 2*(2*A) by ring]
  exact Sparse.delta (F:=fun m i => Track.delta y (fun n => F (k+((m:ZMod L),(n:ZMod L))) i))
    (fun m => Sparse.delta (F:=fun n => F (k+((m:ZMod L),(n:ZMod L)))) (fun _ => hf _) y) x

omit [NeZero L] in
theorem Sparse.squares (hf : Sparse B f) (he : ∀ i, |f i| ≤ A) :
    ∑ i, (f i)^2 ≤ B*A^2 := by
  rw [←sum_subset (subset_univ (univ.filter fun i => f i ≠ 0)) (by
    intro i _ hi
    have hh : f i = 0 := not_ne_iff.mp fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    simp [hh])]
  refine (sum_le_sum fun i _ => by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (he i) 2).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hf (sq_nonneg _)


omit [NeZero L] in
theorem Sparse.dom {f g : J → ℝ} (hf : Sparse B f) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ f i) :
    Sparse B g := by
  refine le_trans ((Nat.cast_le (α:=ℝ)).mpr (card_le_card ?_)) hf
  exact fun i h => mem_filter.mpr ⟨mem_univ _,fun he => (mem_filter.mp h).2
    (le_antisymm ((hg i).2.trans_eq he) (hg i).1)⟩

variable (h : Data α η A C d F) (hs : ∀ k l, Sparse B (F k l))
include h hs

theorem Data.sparse (p : Site L) : Sparse B (lift α C F p) :=
  (hs ..).dom (h.support p)

def weight (α C B : ℝ) := (B+B)*(2*(C*Fringe.factor α))^2

theorem Data.error (k l : Site L) :
    ∑ i, (F k l i - lift α C F (k+l) i)^2 ≤ weight α C B * radius k l ^ 2 := by
  rw [weight,mul_assoc,←mul_pow]
  exact ((hs k l).sub (h.sparse hs (k+l))).squares fun i =>
    (h.compatible i).error h.price k l

theorem Data.increment (p q : Site L) :
    ∑ i, (lift α C F p i - lift α C F q i)^2 ≤ weight α C B * gap p q ^ 2 := by
  rw [weight,mul_assoc,←mul_pow]
  exact ((h.sparse hs p).sub (h.sparse hs q)).squares fun i =>
    extend_lip h.price (fun k l => F k l i) p q

theorem Data.displaced (k l p : Site L) :
    ∑ i, (F k l i - lift α C F p i)^2 ≤
      weight α C B * (radius k l + gap (k+l) p)^2 := by
  rw [weight,mul_assoc,←mul_pow,mul_add]
  refine ((hs k l).sub (h.sparse hs p)).squares fun i =>
    (abs_sub_le _ (lift α C F (k+l) i) _).trans ?_
  exact add_le_add ((h.compatible i).error h.price k l)
    (extend_lip h.price (fun k l => F k l i) ..)

end Patchwork
end Moat
