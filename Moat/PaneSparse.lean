module

public import Moat.PaneDiff

/-! # Support cardinalities for all four parts of the difference expansion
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


def Few (B : ℝ) (f : Site L → ℝ) :=
  ((univ.filter fun i => f i ≠ 0).card:ℝ) ≤ B

theorem Few.sum (hf : Few A f) (hg : Few B g) : Few (A+B) (fun i => f i + g i) := by
  have h : (univ.filter fun i => f i+g i ≠ 0) ⊆
      (univ.filter fun i => f i ≠ 0) ∪ (univ.filter fun i => g i ≠ 0) := by
    intro i hi
    by_cases he : f i = 0
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by simpa [he] using (mem_filter.mp hi).2⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,he⟩)
  refine ((Nat.cast_le (α:=ℝ)).mpr ((card_le_card h).trans (card_union_le ..))).trans ?_
  rw [Nat.cast_add]
  exact add_le_add hf hg

theorem Few.prod (hf : Few B f) (g : Site L → ℝ) : Few B (fun i => g i * f i) := by
  refine le_trans ((Nat.cast_le (α:=ℝ)).mpr (card_le_card ?_)) hf
  exact fun i h => mem_filter.mpr ⟨mem_univ _,right_ne_zero_of_mul (mem_filter.mp h).2⟩

theorem Few.sub (hf : Few A f) (hg : Few B g) : Few (A+B) (fun i => f i - g i) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.sum (hg.prod (fun _ => -1))

theorem Few.delta {F : ℕ → Site L → ℝ} (h : ∀ n, Few A (F n)) (x : Ix H) :
    Few (2*A) (fun i => Track.delta x (fun n => F n i)) := by
  unfold Track.delta
  by_cases he : x.2 = true
  · simp only [ite_eq_left he,two_mul]
    exact ((h _).sub (h _)).prod _
  simp only [ite_eq_right he,two_mul]
  exact (show Few A (F 0) from h 0).trans (le_add_of_nonneg_right
    ((Nat.cast_nonneg _).trans (h 0)))

theorem Few.diff {F : Site L → Site L → ℝ} (hf : ∀ q, Few A (F q))
    (x y : Ix H) (k : Site L) :
    Few (4*A) (fun i => Track.diff k x y (fun q => F q i)) := by
  rw [show (4:ℝ)*A = 2*(2*A) by ring]
  exact Few.delta (F:=fun m i => Track.delta y (fun n => F (k+((m:ZMod L),(n:ZMod L))) i))
    (fun m => Few.delta (F:=fun n => F (k+((m:ZMod L),(n:ZMod L)))) (fun _ => hf _) y) x

theorem Few.squares (hf : Few B f) (he : ∀ i, |f i| ≤ A) :
    ∑ i, (f i)^2 ≤ B*A^2 := by
  rw [←sum_subset (subset_univ (univ.filter fun i => f i ≠ 0)) (by
    intro i _ hi
    have hh : f i = 0 := not_ne_iff.mp fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    simp [hh])]
  refine (sum_le_sum fun i _ => by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (he i) 2).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hf (sq_nonneg _)

theorem Frame.few (hz : Frame r Z) (k : Site L) :
    Few (4000000*Z.card) (fun i => Pane.kernel Z (k-i)) := hz.count k

theorem Frame.beams (hz : Frame r Z) (f g : Site L → ℝ) (P q : Site L) :
    Few (4000000*Z.card) (fun i => beam Z f g P i q) :=
  (hz.few q).prod (fun _ => angular f g P q)

end Pane
end Moat
