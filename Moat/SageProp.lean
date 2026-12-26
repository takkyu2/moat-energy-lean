module

public import Moat.SageInverse
public import Moat.SageTrack

/-! # Freezing the endpoint in the signed denominator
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

theorem prop (hL : 4 ∣ L) (h : 𝑯) (hd : Tame C φ)
    (hc : C ≤ 1/x) (he : 0 ≤ ε) (hs : 4*C*𝒔 ≤ 1)
    (hz : height ζ ≤ ε*w) (hq : ‖land ζ-LZ.Q‖ ≤ x^350)
    (hσ : 0 ≤ σ) (hb : 4*C*σ ≤ w)
    (hj : 𝑫 j ≠ 0) :
    |w^2 * 𝒑 v 𝒖 (ζ+j) - 𝑨⁻¹| ≤ 12*C*𝒔*𝑨⁻¹ := by
  have hw := h.width
  have hx := h.pos
  have hc' := zero_lt_one.trans_le hd.one
  have ht : 0 ≤ 𝒔 := by unfold Sage.slide; positivity
  have hu := scalar (u:=radialIndex w v^2 + radialIndex w 𝒖^2) hc' ht hs
    (abs_nonneg _) (abs_nonneg _) (by positivity) (end_floor hL h hd hc hj)
    (motion hL h hd hj hz hq)
  have hh : σ ≤ height (ζ+j) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*C)
    rw [height_eq hw]
    linarith only [hb,mul_le_mul_of_nonneg_left hu.1 hw.le]
  have hh' : σ^2 ≤ PairLog.sumSq v 𝒖 (ζ+j) :=
    (pow_le_pow_left₀ hσ hh 2).trans (le_add_of_nonneg_left (by positivity))
  have h₁ := hu.2
  simp only [sq_abs] at h₁
  rw [PairLog.propagator,max_eq_right hh',PairLog.sumSq,Cove.denom]
  simp only [height_eq hw,mul_pow,sq_abs,←mul_add]
  rw [mul_inv_rev,mul_left_comm,mul_inv_cancel₀ (by positivity),mul_one]
  exact h₁

end Sage
end Moat
