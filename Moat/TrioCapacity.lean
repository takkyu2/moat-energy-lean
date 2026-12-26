module

public import Moat.TrioLink
public import Moat.ChordMetric

/-! # Compatible centers belong to the intersection of two enlarged shells
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Trio
open Moat.Lens
variable {L : ℕ} [NeZero L] {I : Type} [Fintype I]
    {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {U : Site L → I → ℝ} {T : Site L → I → E →ₗ[ℂ] F}
    {Z : Finset (Site L)} {v : Site L → E} {ρ : Site L → ℝ} {A M D : ℝ}


open Moat.Chords
variable {s : ℝ}

def joint (P : Site L) (s : ℝ) :=
  univ.filter fun q => height q ≤ s ∧ height (P-q) ≤ s

theorem shift (k z : Site L) : height (k+z) ≤ height k + 2*gap z 0 := by
  have hh := gap_shift z 0 k
  rw [zero_add,add_comm z] at hh
  exact (change_g (k+z) k).trans (add_le_add le_rfl hh)

omit [Fintype I] [InnerProductSpace ℂ E] in
theorem neighbor (hz : ∀ z ∈ Z, gap z 0 ≤ s) (hs : 0 ≤ s)
    (hr : ∀ k, ρ k ≠ 0 → height k ≤ s) (hv : ∀ q, v q ≠ 0 → height q ≤ s)
    {t a b : Site L} (hl : links Z U ρ v t a b) :
    -b ∈ joint (t+a) (5*s) := by
  obtain ⟨_,_,p,q,hp,hq,_,h₂,h⟩ := hl
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · have he := gap_shift (b+q) 0 (-b)
    rw [show b+q + -b=q by abel,zero_add,gap_comm q] at he
    linarith only [change_g (-b) q,hv q h₂,he,hz _ hq,hs]
  rw [show t+a - -b = t-p-q+(a+p)+(b+q) by abel]
  linarith only [shift (t-p-q) (a+p),shift (t-p-q+(a+p)) (b+q),hr _ h,hz _ hp,hz _ hq]

omit [Fintype I] [InnerProductSpace ℂ E] in
theorem degree_le (hz : ∀ z ∈ Z, gap z 0 ≤ s) (hs : 0 ≤ s)
    (hr : ∀ k, ρ k ≠ 0 → height k ≤ s) (hv : ∀ q, v q ≠ 0 → height q ≤ s)
    (hd : 0 ≤ D) (hj : ∀ P, U P ≠ 0 → ((joint P (5*s)).card:ℝ) ≤ D)
    (t : Site L) : degree (links Z U ρ v t) D := by
  intro a
  by_cases hu : U (t+a) = 0
  · have he : univ.filter (links Z U ρ v t a) = ∅ :=
      filter_eq_empty_iff.mpr fun _ _ hh => hh.1 hu
    rw [he,card_empty,Nat.cast_zero]
    exact hd
  refine le_trans ?_ (hj (t+a) hu)
  apply Nat.cast_le.mpr
  exact card_le_card_of_injOn Neg.neg
    (fun b hb => neighbor hz hs hr hv (mem_filter.mp hb).2) (neg_injective.injOn)

end Trio
end Moat
