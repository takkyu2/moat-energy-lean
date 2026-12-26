module

public import Moat.SplitLegUnique
public import Moat.SplitLegSym

/-! # Decomposing the diagonal of the trimer into three disjoint assignments
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace SplitLeg
open Contour Chords Bristle
open Offset hiding value
variable {L : ℕ} [NeZero L] {Q i j p q k l : Site L} {H a w t r ρ : ℝ}
    {T U : Duet.Kernel L} {f : Site L → ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
local notation "𝕄" => TripleSquare.weight Q (Tiles.mass w)
set_option exponentiation.threshold 5000
def regular (a H : ℝ) (q : Site L) := a/2 ≤ axis q ∧ height q ≤ H
def close (Q : Site L) (a H ρ : ℝ) (p : Site L) :=
  axis p < a/2 ∧ height p ≤ H ∧ gap (p-Q) 0 ≤ ρ

def placed (Q : Site L) (a H ρ : ℝ) (U : Duet.Kernel L) :=
  ∀ p q, U p q ≠ 0 → close Q a H ρ p ∧ regular a H q ∧ regular a H (Q-p-q)

omit [NeZero L] in
theorem first_ne (h : first a T p q ≠ 0) : axis p < a/2 ∧ T p q ≠ 0 := by
  by_cases hp : axis p < a/2
  · exact ⟨hp,by simpa only [first,pick,ite_eq_left hp,one_mul] using h⟩
  exact False.elim (h (by rw [first,pick,ite_eq_right hp,zero_mul]))

omit [NeZero L] in
theorem fixed (ht : Duet.Full Q T) (p q : Site L) :
    first a T p q = first a T p (Q-p-q) := by rw [first,first,flip ht]

omit [NeZero L] in
theorem parts (ht : Duet.Full Q T) (hu : unique Q a T) (p q : Site L) :
    T p q = first a T p q + first a T q p + first a T (Q-p-q) q := by
  rw [first,first,first,←ht.1 p q,←ht.2 p q,←add_mul,←add_mul]
  by_cases hz : T p q = 0
  · rw [hz,mul_zero]
  rw [show _ + pick a (Q-p-q) = 1 from hu p q hz,one_mul]

theorem project (hL : 4 ∣ L) (ha : 0 < a) (hh : 0 < H) (hg : H ≤ (a/2)^2)
    (hr : 2*(10^46*(H/(a/2))) ≤ ρ) (hs : ρ < a/2) (ht : Pollen.active 𝑺 a T) :
    unique 𝑺 a (cut 𝑺 H T) ∧ placed 𝑺 a H ρ (first a (cut 𝑺 H T)) := by
  have hu : unique 𝑺 a (cut 𝑺 H T) := fun p q h =>
    one hL ha hh hg (hr.trans_lt hs) (cut_live h).1 (ht p q (cut_live h).2)
  refine ⟨hu,?_⟩
  intro p q h
  obtain ⟨hp,hv⟩ := first_ne h
  obtain ⟨⟨h₁,h₂,h₃⟩,_⟩ := cut_live hv
  have he := hu p q hv
  simp only [TripleSquare.legs,pick,ite_eq_left hp] at he
  have ht : a/2 ≤ axis q ∧ a/2 ≤ axis (𝑺-p-q) := by
    split_ifs at he <;> norm_num at he
    exact ⟨by linarith,by linarith⟩
  have hh' : 10^46*(H/(a/2)) < a/2 := by linarith only [hr,hs,ha]
  exact ⟨⟨hp,h₁,(near_tip hL ha hh hg hh' ht.1 ht.2 h₁ h₂ h₃).trans hr⟩,⟨ht.1,h₂⟩,ht.2,h₃⟩

end SplitLeg
end Moat
