module

public import Moat.SageRotate
public import Moat.OffsetWaste

/-! # An integrable radial majorant for either returning momentum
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

omit [NeZero L] in
theorem radial (hw : 0 < w) (hc : 1 ≤ C) (he : 1 ≤ 4*C^2*a)
    (ha : radialIndex w P ^ 2 ≤ a) : a⁻¹ ≤ 16*C^2 * Track.weight w P := by
  have hp : 0 < a := pos_of_mul_pos_right (zero_lt_one.trans_le he) (by positivity)
  have hh := ha.trans (le_mul_of_one_le_left hp.le (by nlinarith : 1 ≤ 4*C^2))
  rw [←one_div,weight_form hw,←mul_div_assoc,div_le_div_iff₀ hp (by positivity)]
  have hu := sq_nonneg (1-|radialIndex w P|)
  rw [sub_sq,sq_abs] at hu
  rw [one_mul,add_sq,sq_abs]
  linarith only [hu,he,hh]

theorem floor (hL : 4 ∣ L) (h : Scale x L α B w) (hd : Tame C φ) (hc : C ≤ 1/x)
    (hj : 𝑫 j ≠ 0) (v : Site L) : 1 ≤ 4*C^2*Cove.denom w j v := by
  have hf := pow_le_pow_left₀ zero_le_one (end_floor hL h hd hc hj) 2
  rw [mul_pow,sq_abs,one_pow,mul_pow] at hf
  rw [Cove.denom]
  linarith only [hf,mul_nonneg (sq_nonneg C) (sq_nonneg (radialIndex w v)),
    mul_nonneg (sq_nonneg C) (sq_nonneg (radialIndex w (other v j)))]

theorem bounded (hc : 1 ≤ C) (hd : |a| ≤ C) (hb : |b| ≤ 1) :
    |Sage.change a b| ≤ 5*C^2 := by
  rw [show Sage.change a b = (2*(b+b)+a)*a by unfold Sage.change;ring]
  exact mixed_bound hb hb hc hd

omit [NeZero L] in
theorem unit (hp : 0 < p) (w : ℝ) (v : Site L) :
    |Cress.weight p w false v| ≤ 1 := by
  exact le_of_sq_le_sq (by rw [sq_abs,one_pow]; exact weight_bound hp ..) zero_le_one

end Sage
end Moat
