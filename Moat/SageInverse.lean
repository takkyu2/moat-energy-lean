module

public import Moat.SageRotate

/-! # A uniform comparison of two endpoint propagators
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
local notation "𝑯" => Scale x L (p^6) (1/p) w

def slide (C ε x : ℝ) := ε+4*x^350*(4*C)

theorem scalar {u : ℝ} (hc : 0 < C) (ht : 0 ≤ t) (hs : 4*C*t ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (he : 1 ≤ 2*C*b)
    (hh : |b-a| ≤ t) :
    1 ≤ 4*C*a ∧
    |(u+a^2)⁻¹ - (u+b^2)⁻¹| ≤ 12*C*t*(u+b^2)⁻¹ := by
  have h₁ : 1 ≤ 4*C*a := by
    linarith only [hs,he,mul_le_mul_of_nonneg_left (abs_le.mp hh).2 hc.le]
  have h₂ : t ≤ a := le_of_mul_le_mul_left (hs.trans h₁) (by positivity)
  have hp := pos_of_mul_pos_right (zero_lt_one.trans_le h₁) (by positivity : 0 ≤ 4*C)
  have hq := pos_of_mul_pos_right (zero_lt_one.trans_le he) (by positivity : 0 ≤ 2*C)
  refine ⟨h₁,?_⟩
  have hh' : |(u+b^2)-(u+a^2)| ≤ 12*C*t*(u+a^2) := by
    rw [show u+b^2-(u+a^2) = (b-a)*(b+a) by ring,abs_mul,abs_of_nonneg (add_nonneg hb ha)]
    have h₃ : b+a ≤ 3*a := by linarith only [h₂,(abs_le.mp hh).2]
    refine (mul_le_mul hh h₃ (by positivity) ht).trans ?_
    have h₄ := mul_le_mul_of_nonneg_right h₁ hp.le
    linarith only [mul_le_mul_of_nonneg_left h₄ ht, mul_nonneg (by positivity : 0 ≤ C*t) hu]
  rw [show (u+a^2)⁻¹ - (u+b^2)⁻¹ =
    ((u+b^2)-(u+a^2))/((u+a^2)*(u+b^2)) by field_simp,abs_div,
    abs_of_pos (by positivity : 0 < (u+a^2)*(u+b^2)),div_le_iff₀ (by positivity)]
  exact hh'.trans_eq (by field_simp)

theorem motion (hL : 4 ∣ L) (h : Scale x L α B w) (hd : Tame C φ)
    (hj : 𝑫 j ≠ 0) (hz : height ζ ≤ ε*w) (hq : ‖land ζ-LZ.Q‖ ≤ x^350) :
    |(|radialIndex w (𝑺+j)| - |radialIndex w (ζ+j)|)| ≤ Sage.slide C ε x := by
  have hw := h.width
  have h₀ := h.pos
  have hh := (mem_filter.mp (show j ∈ Track.ball 0 (4*C*w) from
    Classical.byContradiction fun hn => by
      have hu := high_one h hd hj
      rw [Offset.high,ite_eq_right hn] at hu
      norm_num at hu)).2
  have hk := mul_le_mul (Cove.close hL hq) hh (gap_nonneg ..) (by positivity)
  have h₁ := Cove.translate 𝑺 ζ j
  have h₂ := Cove.translate ζ 𝑺 j
  rw [Offset.tip_height hL] at h₁ h₂
  rw [gap_comm ζ 𝑺] at h₂
  apply le_of_mul_le_mul_left _ hw
  rw [←abs_of_pos hw,←abs_mul,mul_sub,abs_of_pos hw,←height_eq hw,←height_eq hw,
    Sage.slide,abs_le]
  constructor <;> linarith only [h₁,h₂,hz,hk]

end Sage
end Moat
