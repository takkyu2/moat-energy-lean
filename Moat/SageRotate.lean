module

public import Moat.SageScore
public import Moat.CoveFixed

/-! # Center and rotate the total momentum in the endpoint correction
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Sage
open Moat.Chords Moat.Shear Moat.Spectral Moat.Loam Moat.Wren Moat.Flax
open Moat.Cress Moat.Ribbon
variable {L : ℕ} [NeZero L] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v P ζ k l : Site L} {o : Bool} {p w n e r t a b ε θ H α B σ : ℝ}
    {U : Site L → Site L → E} {Y : Bool → Site L → E} {z : Quill.Size}
local notation "𝑉" => volume L
local notation "𝑶" => Loam.cut p w
local notation "𝑾" => Cress.weight p w
local notation "𝑴" => (∑ o, ∑ ζ, ‖fourier (Y o) ζ‖^2)
local notation "𝑹" => Flax.model p w n Y


open Moat.Hyssop Moat.Tulip
variable {φ : Momentum → ℝ} {C x : ℝ} {j q : Site L} {i : Bool}
local notation "𝑰" => Hyssop.ideal w n φ Y
local notation "𝒅" => Hyssop.weight w φ
local notation "𝒑" => PairLog.propagator σ
set_option maxHeartbeats 500000

open Moat.Offset Moat.Drift Moat.Balsa Moat.Tiles
local notation "𝑺" => Duet.tip L
local notation "𝑹₀" => spin L o (Hyssop.sign o ζ)
local notation "𝑫" => Offset.endpoint w φ
local notation "𝒖" => other v j
set_option exponentiation.threshold 5000

def entry (σ p w : ℝ) (φ : Momentum → ℝ) (ζ j v : Site L) :=
  w^2 * (Sage.change (Offset.endpoint w φ j) (Cress.weight p w false v) *
    PairLog.propagator σ v (other v j) (ζ+j))

theorem rotated (hw : 0 < w) (σ p : ℝ) (φ : Momentum → ℝ) (o : Bool) (ζ : Site L) :
    correction σ p w φ o ζ =
      Offset.avg w (entry σ p w φ (spin L o (Hyssop.sign o ζ) ζ)) := by
  let R := spin L o (Hyssop.sign o ζ)
  have hi (j k : Site L) :
      entry σ p w φ (R ζ) (R j) (R k) = w^2*atLeg σ p w φ o ζ (ζ+j) k := by
    rw [entry,atLeg,Hyssop.weight,Tansy.raw,Cove.weight_spin,
      show ζ-(ζ+j) = -j by abel,neg_neg,
      show -j-k = other k j by unfold other; abel,
      show other (R k) (R j) = R (other k j) by simp [other],←map_add,Cove.prop_spin]
  have he : (∑ j, ∑ v, entry σ p w φ (R ζ) j v) =
      ∑ j, ∑ k, w^2*atLeg σ p w φ o ζ (ζ+j) k := by
    symm
    refine Fintype.sum_equiv R.toEquiv _ _ fun j => ?_
    exact Fintype.sum_equiv R.toEquiv _ _ fun k => (hi j k).symm
  rw [correction,Offset.avg,he]
  rw [← Equiv.sum_comp (Equiv.addLeft ζ) (fun v => ∑ k, atLeg σ p w φ o ζ v k)]
  simp only [Equiv.coe_addLeft,←mul_sum]
  field_simp

end Sage
end Moat
