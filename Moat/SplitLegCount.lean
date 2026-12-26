module

public import Moat.SplitLegUnique
public import Moat.SplitLegSym

/-! # Recovering a full symmetric weight from one placement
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
omit [NeZero L] in
theorem pick_sq (a : ℝ) (p : Site L) : pick a p ^ 2 = pick a p := by
  rw [pick]; split <;> norm_num

theorem count (ht : Duet.Full Q T) (hu : unique Q a T) (hf : Duet.Full Q U) :
    (∑ q, ∑ p, U p q*T p q^2) = 3 * ∑ q, ∑ p, U p q * first a T p q^2 := by
  let W : Duet.Kernel L := fun p q => U p q * T p q^2
  have hw : Duet.Full Q W := by
    constructor
    · intro p q;unfold W;rw [hf.1,ht.1]
    intro p q;unfold W;rw [hf.2,ht.2]
  have hh (p q : Site L) : U p q*T p q^2 = TripleSquare.legs Q (pick a) p q * W p q := by
    by_cases he : T p q = 0
    · simp [W,he]
    rw [hu p q he,one_mul]
  simp_rw [hh]
  rw [TripleSquare.contract hw]
  congr 1
  simp only [Duet.marginal,mul_sum]
  rw [sum_comm (f:=fun q p => U p q * first a T p q ^ 2)]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [first,mul_pow,pick_sq]
  unfold W
  rw [hf.1 q p,ht.1 q p]
  ring

theorem first_norm (ht : Duet.Full Q T) (hu : unique Q a T) :
    Duet.second T = 3*Duet.second (first a T) := by
  have hh := count (U:=fun _ _ => 1) ht hu ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  simp only [one_mul] at hh
  rw [Duet.second,Duet.second,hh,mul_left_comm]

end SplitLeg
end Moat
