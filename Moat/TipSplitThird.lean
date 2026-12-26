module

public import Moat.FarSplitResult

/-! # Returning the missing placement to a pair of regular spectator legs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace TipSplit
open FourLeg Chords SplitLeg
variable {L : ℕ} [NeZero L] {Q P k l p q u v : Site L} {e : Bool}
    {t a b Y w h H D K C ε r ρ β Z : ℝ} {T U : Duet.Kernel L} {A B : Array4 L ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
set_option exponentiation.threshold 5000
variable {i j : ZMod L}
local notation "𝑸" => FarSplit.pole L e
local notation "𝒓" => 𝑺+FarSplit.pole L e
def last (U : Duet.Kernel L) (p q : Site L) := U (𝑺-p-q) q

theorem second_last (U : Duet.Kernel L) : Duet.second (last U) = Duet.second U := by
  exact congrArg ((𝑽^2)*·) (trade_sum 𝑺 (fun p q => U p q^2))

omit [NeZero L] in
theorem swap_last (ht : Duet.Full 𝑺 T) :
    Slice.swap (last (first a T)) = last (first a T) := by
  funext p q
  rw [Slice.swap,last,last,show 𝑺-q-p = 𝑺-p-q by abel, fixed ht (𝑺-p-q) p,
    show 𝑺-(𝑺-p-q)-p = q by abel]

omit [NeZero L] in
theorem placements (ht : Duet.Full 𝑺 T) (hu : SplitLeg.unique 𝑺 a T) :
    first a T + Slice.swap (first a T) + last (first a T) = T := by
  funext p q
  exact (parts ht hu p q).symm

omit [NeZero L] in
theorem last_support (hm : placed 𝑺 a H ρ U) (he : last U p q ≠ 0) :
    regular a H p ∧ regular a H q ∧ close 𝑺 a H ρ (𝑺-p-q) := by
  obtain ⟨hl,hq,hp⟩ := hm (𝑺-p-q) q he
  rw [show 𝑺-(𝑺-p-q)-q=p by abel] at hp
  exact ⟨hp,hq,hl⟩

end TipSplit
end Moat
