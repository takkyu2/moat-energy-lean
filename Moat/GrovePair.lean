module

public import Moat.GroveReal

/-! # Exact recovery of a rank-one line from the two kinetic orientations
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Grove

open Moat.Skein Moat.Chords Moat.Mirror Moat.Spectral
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Fintype J] [Nonempty I]
  {a b d t r B C D σ α R e : ℝ} {ψ : Wave (Site L)} {S : Finset (Site L)}
  {P k p q : Site L} {V : J → Mirror.Test I L}
  {A : Symbol L J} {F : Site L → Site L → Wave (Space I (Site L))}
  {U : Input L J (Wave (Space I (Site L)))}
local notation "𝑉" => volume L
local notation "𝑯" => Aegis.main I r S

open Moat.Record
variable {G : ℝ} {M : Site L → Site L → J → ℝ}
  {f : Site L → ℝ} {H : J → Site L → ℝ}
local notation "𝑼" => Stem.input r V ψ

def tensor (f : Site L → ℝ) (H : J → Site L → ℝ) (k p : Site L) (j : J) := f k*H j p
def flip (M : Site L → Site L → J → ℝ) (k p : Site L) := M p k

omit [NeZero L] [Fintype J] in
theorem nonzero {k p : Site L} (h : tensor f H k p ≠ 0) : f k ≠ 0 ∧ ∃ j, H j p ≠ 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  change f k * H j p ≠ 0 at hj
  exact ⟨left_ne_zero_of_mul hj,j,right_ne_zero_of_mul hj⟩

omit [NeZero L] in
theorem weights (hs : 0 < σ) (hh : σ^2 ≤ pairSq k p) :
    ratio σ k p + ratio σ p k = 1 := by
  have he : pairSq p k = pairSq k p := add_comm ..
  rw [ratio,ratio,inverse,inverse,he,←add_mul,max_eq_right hh]
  exact mul_inv_cancel₀ (lt_of_lt_of_le (pow_pos hs 2) hh).ne'

def response (r : ℝ) (V : J → Mirror.Test I L) (ψ : Wave (Site L)) (f : Site L → ℝ)
    (H : J → Site L → ℝ) := ∑ j, Record.P ψ (tag r (V j)) f (H j)

omit [Nonempty I] in
theorem both (hs : 0 < σ) (hh : ∀ k p, tensor f H k p ≠ 0 → σ^2 ≤ pairSq k p)
    (r : ℝ) (V : J → Mirror.Test I L) (ψ : Wave (Site L)) :
    Skein.direct r (output σ (tensor f H) (Stem.input r V ψ)) ψ +
      Skein.direct r (output σ (flip (tensor f H)) (Stem.input r V ψ)) ψ = response r V ψ f H := by
  rw [realize,realize,response]
  conv => lhs;rhs;rw [sum_comm]
  simp only [Record.P,Spectral.bill,rank,←sum_add_distrib]
  conv => rhs;rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  conv => rhs;rw [sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun j _ => ?_
  rw [flip,atom_comm ψ _ p k,←add_mul,←add_mul]
  change _ = tensor f H k p j * _
  by_cases he : tensor f H k p = 0
  · simp [he]
  rw [weights hs (hh _ _ he),one_mul]

end Grove
end Moat
