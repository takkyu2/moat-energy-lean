module

public import Moat.TulipResult

/-! # Use a signed rotation to put each exchange row at the positive horizontal endpoint
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cove
open Moat.Chords Moat.Shear Moat.Spectral Moat.Ribbon Moat.Tiles
open Moat.Fiber Moat.Offset Moat.Drift
variable {L : ℕ} [NeZero L] {v P ζ j k l : Site L} {o i : Bool}
    {x p w n e r t a b ε θ H α B σ : ℝ}
local notation "𝑉" => volume L
local notation "𝑶" => Loam.cut p w
local notation "𝑺" => Duet.tip L
local notation "𝒖" => other v j
local notation "𝑮" => PairLog.sumSq (other v j) (ζ+j) v
set_option exponentiation.threshold 5000

open Moat.Balsa
local notation "𝑹" => spin L o i
local notation "𝑾" => Cress.weight p w

theorem weight_spin (p w : ℝ) (o i : Bool) (v : Site L) :
    Cress.weight p w false (spin L o i v) = Cress.weight p w o v := by
  rw [Cress.weight,Cress.weight,Cress.preserve]
  split
  · exact Cress.spin_value w o i v
  rfl

theorem prop_spin (σ : ℝ) (o i : Bool) (k l v : Site L) :
    PairLog.propagator σ (spin L o i k) (spin L o i l) (spin L o i v) =
      PairLog.propagator σ k l v := by
  simp only [PairLog.propagator,PairLog.sumSq,spin_height]

theorem turn (σ p w : ℝ) (o i : Bool) (ζ : Site L) :
    Tulip.cross σ p w o ζ = Tulip.cross σ p w false (spin L o i ζ) := by
  unfold Tulip.cross
  congr 1
  refine Fintype.sum_equiv (spin L o i).toEquiv _ _ fun v => ?_
  refine Fintype.sum_equiv (spin L o i).toEquiv _ _ fun k => ?_
  change Tulip.across σ p w o ζ v k =
    Tulip.across σ p w false (spin L o i ζ) (spin L o i v) (spin L o i k)
  rw [Tulip.across,Tulip.across,weight_spin,weight_spin,←map_sub,←map_sub,prop_spin]

theorem rotated (σ p w : ℝ) (ζ : Site L) :
    Tulip.cross σ p w false ζ =
      (∑ j, ∑ v, 2*Cress.weight p w false v*Cress.weight p w false (other v j)*
        PairLog.propagator σ (other v j) (ζ+j) v)/(w*𝑉^2) := by
  rw [Tulip.cross,sum_comm (f:=fun j v => 2*Cress.weight p w false v*
    Cress.weight p w false (other v j)*PairLog.propagator σ (other v j) (ζ+j) v)]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  rw [←Offset.other_sum v (Tulip.across σ p w false ζ v)]
  refine sum_congr rfl fun j _ => ?_
  rw [Tulip.across,show ζ-v-other v j=ζ+j by unfold other;abel]

end Cove
end Moat
