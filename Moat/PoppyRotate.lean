module

public import Moat.PoppyCost

/-! # Orienting the moving three-body response in recoil coordinates
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Poppy
open Moat.Chords Moat.Shear Moat.Spectral Moat.Loam Moat.Wren Moat.Flax
open Moat.Cress Moat.Ribbon
variable {L : ℕ} [NeZero L] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v P ζ k l : Site L} {o : Bool} {p w n e r t a b ε θ α B σ : ℝ}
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

local notation "𝑨" => (Cove.denom w j v)
local notation "𝒔" => (Sage.slide C ε x)
local notation "𝑯" => Scale x L (p^6) (1/p) w


variable {u : Site L} {β : Transfer.Point → ℝ}
    {G H : Site L → Site L → Site L → E}
local notation "𝑩" => β (Dill.point w j v)
local notation "𝑮" => Cumin.ideal w β o (Y o)
local notation "𝝇" => Hyssop.sign o ζ
local notation "𝑲" => Site L
local notation "𝓑" => (Dill.sample w β o (Hyssop.sign o ζ))
set_option maxHeartbeats 1000000

local notation "𝒛" => Offset.value w
local notation "𝒞" => Peony.change (𝒛 v) (𝒛 𝒖) (𝑫 j) 𝑩
local notation "𝑱₀" => (24*C*w)
local notation "𝑽₀" => (2*C*w)

def entry (σ w : ℝ) (φ : Momentum → ℝ) (β : Transfer.Point → ℝ) (ζ j v : 𝑲) :=
  Peony.change (Offset.value w v) (Offset.value w (other v j)) (Offset.endpoint w φ j)
    (β (Dill.point w j v)) * (w^2 * PairLog.propagator σ v (other v j) (ζ+j))

theorem rotated (hw : 0 < w) (σ : ℝ) (φ : Momentum → ℝ) (β : Transfer.Point → ℝ)
    (o : Bool) (ζ : Site L) :
    correction σ w φ β o ζ =
      Offset.avg w (entry σ w φ β (spin L o (Hyssop.sign o ζ) ζ)) := by
  let R := spin L o (Hyssop.sign o ζ)
  have hi (j v : Site L) :
      entry σ w φ β (R ζ) (R j) (R v) = w^2*atLeg σ w φ β o ζ (ζ+j) v := by
    simp only [entry,atLeg,Hyssop.weight,Tansy.raw,Dill.sample,
      show ζ-(ζ+j) = -j by abel,neg_neg,add_sub_cancel_left,
      show -j-v = other v j by unfold other; abel,
      show other (R v) (R j) = R (other v j) by simp [other],←map_add]
    rw [Cress.spin_value,Cress.spin_value,Cove.prop_spin,
      PairLog.prop_rotate σ (ζ+j) v (other v j)]
    ring
  have he : (∑ j, ∑ v, entry σ w φ β (R ζ) j v) =
      ∑ j, ∑ v, w^2*atLeg σ w φ β o ζ (ζ+j) v := by
    symm
    refine Fintype.sum_equiv R.toEquiv _ _ fun j => ?_
    exact Fintype.sum_equiv R.toEquiv _ _ fun v => (hi j v).symm
  rw [correction,Offset.avg,he]
  rw [← Equiv.sum_comp (Equiv.addLeft ζ) (fun k => ∑ u, atLeg σ w φ β o ζ k u)]
  simp only [Equiv.coe_addLeft,←mul_sum]
  field_simp

end Poppy
end Moat
