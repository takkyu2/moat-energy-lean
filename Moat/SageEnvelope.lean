module

public import Moat.SageFrozen

/-! # Summing errors supported at one endpoint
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

open Moat.Fiber
local notation "𝑭" => Fiber.Far (p^6) (1/p) w
local notation "𝑬" => waste (p^6) (1/p) w
local notation "𝜌" => (wasteBound (p^6) (1/p))

theorem integrate {F G : Site L → Site L → ℝ} {f : Site L → Site L → ℝ}
    (h : 𝑯) (hc : 1 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hk : ∀ j v, |F j v-G j v| ≤ (a*𝕃 j)*f j v)
    (hf : ∀ j, ∑ v, f j v ≤ b*w*𝑉) :
    |Offset.avg w F - Offset.avg w G| ≤ a*b*(2304*C^2) := by
  have hw := h.width
  have hv := volume_pos L
  rw [Offset.avg,Offset.avg,←sub_div,abs_div,abs_of_pos (by positivity : 0 < w^3*𝑉^2),
    div_le_iff₀ (by positivity),←sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g:=fun j => (a*𝕃 j)*(b*w*𝑉))
    (fun j _ => ?_)).trans ?_)
  · rw [←sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun v _ => hk j v).trans ?_)
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (hf j) (mul_nonneg ha (high_pos ..))
  rw [←sum_mul,←mul_sum]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (high_sum h hc) ha)
    (by positivity : 0 ≤ b*w*𝑉)).trans_eq (by ring)

def motionError (C ε x : ℝ) := 960*C^5*Sage.slide C ε x * 32000 * (2304*C^2)

theorem center (hL : 4 ∣ L) (h : 𝑯) (hd : Tame C φ)
    (hc : C ≤ 1/x) (he : 0 ≤ ε) (hs : 4*C*𝒔 ≤ 1)
    (hz : height ζ ≤ ε*w) (hq : ‖land ζ-LZ.Q‖ ≤ x^350)
    (hσ : 0 ≤ σ) (hb : 4*C*σ ≤ w) (hp : 0 < p) :
    |Offset.avg w (entry σ p w φ ζ) -
      Offset.avg w (frozen (L:=L) p w φ)| ≤ motionError C ε x := by
  have hc' := zero_lt_one.trans_le hd.one
  have hx := h.pos
  exact integrate (f:=fun _ => Track.weight w) h hd.one (by unfold Sage.slide; positivity) (by norm_num)
    (fun _ _ => freeze hL h hd hc he hs hz hq hσ hb hp) (fun _ => all_weight h.width (enough h))

end Sage
end Moat
