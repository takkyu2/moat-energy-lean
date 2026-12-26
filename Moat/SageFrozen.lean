module

public import Moat.SageProp

/-! # Fixed endpoint denominators with a summable error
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

local notation "𝑨" => (Cove.denom w j v)
local notation "𝒔" => (Sage.slide C ε x)
local notation "𝑯" => Scale x L (p^6) (1/p) w

local notation "𝑲" => Cress.weight p w false
local notation "𝕃" => Offset.high w C
local notation "𝑮" => (16*C^2)

def frozen (p w : ℝ) (φ : Momentum → ℝ) (j v : Site L) :=
  Sage.change (Offset.endpoint w φ j) (Cress.weight p w false v) / Cove.denom w j v

theorem freeze (hL : 4 ∣ L) (h : 𝑯) (hd : Tame C φ)
    (hc : C ≤ 1/x) (he : 0 ≤ ε) (hs : 4*C*𝒔 ≤ 1)
    (hz : height ζ ≤ ε*w) (hq : ‖land ζ-LZ.Q‖ ≤ x^350)
    (hσ : 0 ≤ σ) (hb : 4*C*σ ≤ w) (hp : 0 < p) :
    |entry σ p w φ ζ j v - frozen p w φ j v| ≤
      (960*C^5*𝒔*𝕃 j)*Track.weight w v := by
  have hc' := zero_lt_one.trans_le hd.one
  have hx := h.pos
  have ht : 0 ≤ 𝒔 := by unfold Sage.slide; positivity
  by_cases hj : 𝑫 j = 0
  · simp only [entry,frozen,Sage.change,hj,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      mul_zero,zero_mul,zero_add,zero_div,sub_zero,abs_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (high_pos ..)) (Track.weight_pos ..)
  have hu := prop (v:=v) hL h hd hc he hs hz hq hσ hb hj
  have ht₁ := Sage.radial (P:=v) h.width hd.one (Sage.floor hL h hd hc hj v)
    (by unfold Cove.denom; linarith only [sq_nonneg (radialIndex w 𝒖),
      sq_nonneg (radialIndex w (𝑺+j))])
  have ht₂ := hu.trans (mul_le_mul_of_nonneg_left ht₁ (by positivity))
  have ht₃ := bounded hd.one (show |𝑫 j| ≤ C from hd.bound _) (Sage.unit hp w v)
  rw [entry,frozen,div_eq_mul_inv,mul_left_comm (w^2),←mul_sub,abs_mul,high_one h hd hj]
  exact (mul_le_mul ht₃ ht₂ (abs_nonneg _) (by positivity)).trans_eq (by ring)

end Sage
end Moat
