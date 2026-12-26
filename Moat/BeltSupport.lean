module

public import Moat.BeltSmooth

/-! # Lower and upper payoffs for each averaged bin
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Belt
open Moat.Chords Moat.Ascent Moat.Trio
variable {L N : ℕ} [NeZero L] {i j : Fin N} {k q : Site L}
    {x z ε δ β R b C : ℝ}


theorem active (he : 0 < ε) (hd : 0 < δ) (hd' : δ ≤ 1/20)
    (hk : slot ε δ β i k ≠ 0) :
    pay ε δ i ≤ height k ∧ height k ≤ (1+2*ε)*pay ε δ i ∧ height k < β := by
  rw [slot,Trio.band,Trio.average] at hk
  obtain ⟨v,_,hv⟩ := exists_ne_zero_of_sum_ne_zero hk
  have ht := shift hd hd' (left_ne_zero_of_mul hv) k
  have hg := right_ne_zero_of_mul hv
  rw [value he hd,edge,edge,pay_next] at hg
  split at hg
  · rename_i h
    constructor
    · linarith only [h,ht]
    constructor
    · linarith only [h,ht,pay_lower he hd i,hd]
    · linarith only [h,ht]
  exact (hg rfl).elim

theorem high (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1/20)
    (hk : slot ε δ β i k ≠ 0) :
    δ ≤ height k :=
  (pay_min he he' hd i).trans (active he hd hd' hk).1

theorem budget (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1/20)
    (hk : slot ε δ β i k ≠ 0) :
    δ^2 + height k^2 ≤ (1+9*ε) * pay ε δ i^2 := by
  have hp := pay_lower he hd i
  have hq := pow_le_pow_left₀ hd.le
    (by linarith only [hp,hd] : δ ≤ ε*pay ε δ i) 2
  have hr := pow_le_pow_left₀ (height_nonneg _) (active he hd hd' hk).2.1 2
  linarith only [hr,hq,mul_le_mul_of_nonneg_right
    (pow_le_of_le_one he.le he' (by decide : 2 ≠ 0)) (sq_nonneg (pay ε δ i))]

theorem within (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1/20)
    (hb : β^2 ≤ b) (hk : slot ε δ β i k ≠ 0) :
    δ ≤ height k ∧ pay ε δ i^2 ≤ height k^2 ∧ height k^2 ≤ b := by
  obtain ⟨h₁,_,h₂⟩ := active he hd hd' hk
  exact ⟨high he he' hd hd' hk,pow_le_pow_left₀ (positive he hd i).le h₁ _,
    (pow_le_pow_left₀ (height_nonneg _) h₂.le 2).trans hb⟩

end Belt
end Moat
