module

public import Moat.SageScalar

/-! # The exact signed correction averaged over the centers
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

def atLeg (σ p w : ℝ) (φ : Momentum → ℝ) (o : Bool) (ζ v k : Site L) :=
  change (Hyssop.weight w φ (ζ-v) ζ o) (Cress.weight p w o k) *
    PairLog.propagator σ k (ζ-v-k) v

def correction (σ p w : ℝ) (φ : Momentum → ℝ) (o : Bool) (ζ : Site L) :=
  (∑ v, ∑ k, atLeg σ p w φ o ζ v k)/(w*𝑉^2)

theorem combine (σ : ℝ) (U V : Site L → Site L → E) :
    Lime.diagonal σ U + 4*Anise.signed σ U V =
      2/𝑉^2 * PairLog.total (fun k l v =>
        (‖U (k+l) v‖^2+4*(⟪U (k+l) v,V (l+v) k⟫_ℂ).re)*PairLog.propagator σ k l v) := by
  simp only [Lime.diagonal,Anise.signed,PairLog.total,add_mul,mul_assoc,sum_add_distrib,←mul_sum]
  ring

theorem score (hs : Active θ w Y) (hw : w ≤ 1/4) (ht : θ ≤ 1/8)
    (hn : 0 < n) (hw' : 0 < w) (σ p : ℝ) (φ : Momentum → ℝ) :
    Lime.diagonal σ (Hyssop.ideal w n φ Y) +
      4*Anise.signed σ (Hyssop.ideal w n φ Y) (Flax.model p w n Y) =
      w/(8*n^2)*Tulip.score Y (correction σ p w φ) := by
  have hv := volume_pos L
  rw [combine,Tulip.total,Tulip.score]
  simp only [add_sub_cancel,show ∀ ζ v k : Site L, ζ-v-k+v=ζ-k by intros;abel,
    Sage.axis hs hw ht,sum_mul,mul_sum]
  refine sum_congr rfl fun ζ _ => ?_
  rw [Tulip.three]
  refine sum_congr rfl fun o _ => ?_
  simp only [correction,sum_div,sum_mul,mul_sum,atLeg]
  refine sum_congr rfl fun v _ => sum_congr rfl fun k _ => ?_
  field_simp
  ring

end Sage
end Moat
