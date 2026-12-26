module

public import Moat.CoralResult

/-! # Polarization on a second arc of fixed angular extent
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Opal
open Moat.Chords Moat.Shear Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L} {k p P q : Site L}
    {w t r η θ α B a b x y u v d δ : ℝ}
local notation "𝑉" => volume L
local notation "𝒔" => Chords.s (L:=L)
local notation "𝒄" => Chords.c (L:=L)
local notation "𝒈" => Tariff.band (L:=L)


open Moat.Coral Moat.Fiber Moat.Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : Skein.Input L Bool E} {μ σ : Site L → ℝ} {H : Bool → Site L → ℝ}

def separated (P k : Site L) :=
  (|𝒄 k.1-1/3| ≤ 3/100 ∧ 𝒔 P.1 * 𝒔 k.1 ≤ 0) ∧
  (|𝒄 k.2-2/3| ≤ 3/100 ∧ 𝒔 P.2 * 𝒔 k.2 ≤ 0)

def band (P : Site L) (w : ℝ) :=
  univ.filter fun k => separated P k ∧ -2*w ≤ 𝒈 k ∧ 𝒈 k ≤ -w

theorem member (hw : 0 < w) (hw' : w ≤ 1/100)
    (hi : i ∈ window P.1 (1/3) (1/100)) (hj : j ∈ window P.2 (1-𝒄 i-3*w/2) (w/4)) :
    (i,j) ∈ band P w := by
  obtain ⟨hi₁,hi₂⟩ := (mem_filter.mp hi).2
  obtain ⟨hj₁,hj₂⟩ := (mem_filter.mp hj).2
  obtain ⟨hi₃,hi₄⟩ := abs_le.mp hi₁
  obtain ⟨hj₃,hj₄⟩ := abs_le.mp hj₁
  have he : 𝒈 (i,j) = 𝒄 i + 𝒄 j - 1 := rfl
  refine mem_filter.mpr ⟨mem_univ _,⟨⟨hi₁.trans (by norm_num),hi₂⟩,⟨?_,hj₂⟩⟩,?_,?_⟩
  · exact abs_le.mpr ⟨by linarith,by linarith⟩
  · linarith
  linarith

theorem size (hw : 0 < w) (hw' : w ≤ 1/100) (hl : step L ≤ w/4) (P : Site L) :
    w*𝑉/40000 ≤ ((band P w).card:ℝ) := by
  let I := window P.1 (1/3) (1/100)
  let J := fun i => window P.2 (1-𝒄 i-3*w/2) (w/4)
  have hI : 1/100*L/10 ≤ (I.card:ℝ) :=
    node_count (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) P.1
  have hJ (i) (hi : i ∈ I) : w/4*L/10 ≤ ((J i).card:ℝ) := by
    have hs := abs_le.mp (mem_filter.mp hi).2.1
    exact node_count (by positivity) (by linarith) (by linarith) (by linarith) hl P.2
  have hh : I.biUnion (fun i => ({i} : Finset _ ) ×ˢ J i) ⊆ band P w := by
    rintro ⟨i,j⟩ h
    obtain ⟨l,hl,hx⟩ := mem_biUnion.mp h
    obtain ⟨hij,hj⟩ := mem_product.mp hx
    simp only [mem_singleton] at hij
    subst i
    exact member hw hw' hl hj
  have h₀ := card_le_card hh
  rw [card_biUnion] at h₀
  · simp only [card_product,card_singleton,one_mul] at h₀
    have h₁ := sum_le_sum hJ
    rw [sum_const,nsmul_eq_mul] at h₁
    calc
      _ = 1/100*L/10*(w/4*L/10) := by unfold volume;ring
      _ ≤ (I.card:ℝ)*(w/4*L/10) := mul_le_mul_of_nonneg_right hI (by positivity)
      _ ≤ _ := h₁.trans (by exact_mod_cast h₀)
  intro i _ j _ h
  apply disjoint_left.mpr
  rintro ⟨k,l⟩ hi hj
  exact h ((mem_singleton.mp (mem_product.mp hi).1).symm.trans
    (mem_singleton.mp (mem_product.mp hj).1))

end Opal
end Moat
