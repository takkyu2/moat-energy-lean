module

public import Moat.CoralNode

/-! # A radial strip of definite size around a signed diagonal
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Coral
open Moat.Chords Moat.Shear Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L} {k p P q : Site L}
    {w t r η θ α B a b x y u v d δ : ℝ}
local notation "𝑉" => volume L
local notation "𝒔" => Chords.s (L:=L)
local notation "𝒄" => Chords.c (L:=L)
local notation "𝒈" => Tariff.band (L:=L)


def tight (P k : Site L) (η : ℝ) :=
  (|𝒄 k.1-1/2| ≤ 3*η ∧ 𝒔 P.1 * 𝒔 k.1 ≤ 0) ∧
  (|𝒄 k.2-1/2| ≤ 3*η ∧ 𝒔 P.2 * 𝒔 k.2 ≤ 0)

def arc (P : Site L) (η w : ℝ) :=
  univ.filter fun k => tight P k η ∧ -2*w ≤ 𝒈 k ∧ 𝒈 k ≤ -w

theorem row (hw : 0 < w) (hw' : w ≤ η)
    (hi : i ∈ window P.1 (1/2) η) (hj : j ∈ window P.2 (1-𝒄 i-3*w/2) (w/4)) :
    (i,j) ∈ arc P η w := by
  obtain ⟨hi₁,hi₂⟩ := (mem_filter.mp hi).2
  obtain ⟨hj₁,hj₂⟩ := (mem_filter.mp hj).2
  obtain ⟨hi₃,hi₄⟩ := abs_le.mp hi₁
  obtain ⟨hj₃,hj₄⟩ := abs_le.mp hj₁
  have he : 𝒈 (i,j) = 𝒄 i + 𝒄 j - 1 := rfl
  refine mem_filter.mpr ⟨mem_univ _,⟨⟨hi₁.trans (by linarith),hi₂⟩,⟨?_,hj₂⟩⟩,?_,?_⟩
  · exact abs_le.mpr ⟨by linarith,by linarith⟩
  · linarith
  linarith

theorem count (hw : 0 < w) (hw' : w ≤ η) (hη : η ≤ 1/100) (hl : step L ≤ w/4)
    (P : Site L) :
    η*w*𝑉/400 ≤ ((arc P η w).card:ℝ) := by
  let I := window P.1 (1/2) η
  let J := fun i => window P.2 (1-𝒄 i-3*w/2) (w/4)
  have hI : η*L/10 ≤ (I.card:ℝ) :=
    node_count (hw.trans_le hw') (by linarith) (by norm_num) (by norm_num) (by linarith) P.1
  have hJ (i) (hi : i ∈ I) : w/4*L/10 ≤ ((J i).card:ℝ) := by
    have hs := abs_le.mp (mem_filter.mp hi).2.1
    exact node_count (by positivity) (by linarith) (by linarith) (by linarith) hl P.2
  have hh : (∑ i ∈ I, (J i).card) ≤ (arc P η w).card := by
    have hu : (arc P η w).card = ∑ i : ZMod L, ∑ j : ZMod L,
        if (i,j) ∈ arc P η w then 1 else 0 := by
      rw [←Fintype.sum_prod_type' (fun i j => if (i,j) ∈ arc P η w then (1:ℕ) else 0)]
      simp
    rw [hu]
    refine le_trans ?_ (sum_le_sum_of_subset (subset_univ I))
    apply sum_le_sum
    intro i hi
    rw [show (J i).card = ∑ j : ZMod L, if j ∈ J i then (1:ℕ) else 0 by simp]
    exact sum_le_sum fun j _ => by
      split
      next hj => split <;> first | exact le_rfl | exact False.elim (by exact ‹(i,j) ∉ arc P η w› (Coral.row hw hw' hi hj))
      exact Nat.zero_le _
  have h₁ := sum_le_sum hJ
  rw [sum_const,nsmul_eq_mul] at h₁
  calc
    _ = η*L/10*(w/4*L/10) := by unfold volume;ring
    _ ≤ (I.card:ℝ)*(w/4*L/10) := mul_le_mul_of_nonneg_right hI (by positivity)
    _ ≤ _ := h₁.trans (by exact_mod_cast hh)

end Coral
end Moat
