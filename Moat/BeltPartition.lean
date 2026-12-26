module

public import Moat.Belt

/-! # A geometric partition with exact telescoping and an upper radial stop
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


def after (ε δ β : ℝ) (k : Site L) (i : ℕ) : ℝ :=
  if edge ε δ i ≤ height k ∧ height k < β - 2*δ then 1 else 0

def raw (ε δ β : ℝ) (i : Fin N) (k : Site L) :=
  after ε δ β k i - after ε δ β k (i+1 : ℕ)

def slot (ε δ β : ℝ) (i : Fin N) (k : Site L) := Trio.band δ (raw ε δ β i) k

omit [NeZero L] in
theorem value (he : 0 < ε) (hd : 0 < δ) (β : ℝ) (i : Fin N) (k : Site L) :
    raw ε δ β i k =
      if edge ε δ i ≤ height k ∧ height k < edge ε δ (i+1:ℕ) ∧ height k < β-2*δ
      then 1 else 0 := by
  have h := ordered he hd (Nat.lt_succ_self i.val)
  simp only [raw,after]
  split_ifs with h₁ h₂ h₃ <;> norm_num
  all_goals grind

omit [NeZero L] in
theorem telescope (ε δ β : ℝ) (N : ℕ) (k : Site L) :
    ∑ i : Fin N, raw ε δ β i k = after ε δ β k 0 - after ε δ β k N := by
  exact (Fin.sum_univ_eq_sum_range (fun i => after ε δ β k i -
    after ε δ β k (i+1)) N).trans (sum_range_sub' _ _)

omit [NeZero L] in
theorem raw_good (he : 0 < ε) (hd : 0 < δ) (β : ℝ) (i : Fin N) (k : Site L) :
    0 ≤ raw ε δ β i k ∧ |raw ε δ β i k| ≤ 1 := by
  rw [value he hd]
  split <;> norm_num

omit [NeZero L] in
theorem sum_le (ε δ β : ℝ) (N : ℕ) (k : Site L) :
    ∑ i : Fin N, raw ε δ β i k ≤ 1 := by
  rw [telescope,after,after]
  split <;> split <;> norm_num

omit [NeZero L] in
theorem sum_eq (hd : 0 < δ) (hβ : β ≤ 1) (hn : 1 ≤ pay ε δ N) (k : Site L)
    (hk : edge ε δ 0 ≤ height k) (hk' : height k < β-2*δ) :
    ∑ i : Fin N, raw ε δ β i k = 1 := by
  rw [telescope,after,after,ite_eq_left ⟨hk,hk'⟩,ite_eq_right,sub_zero]
  rw [edge]
  intro h
  linarith only [hd,hβ,hn,h.1,hk']

end Belt
end Moat
