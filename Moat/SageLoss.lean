module

public import Moat.SageEnvelope
public import Moat.SageLocal

/-! # Angular, radial and large-height tails in the signed correction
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

theorem tail_bound (hL : 4 ∣ L) (h : 𝑯) (hd : Tame C φ)
    (hc : C ≤ 1/x) (hp : 0 < p) :
    |frozen p w φ j v-Sage.localTerm x p w φ j v| ≤
      (160*C^4*𝕃 j)*(edge p w v + edge p w 𝒖) := by
  have hn := mul_nonneg (mul_nonneg (by positivity : 0 ≤ 160*C^4) (high_pos w C j))
    (add_nonneg (edge_pos p w v) (edge_pos p w 𝒖))
  by_cases hj : 𝑫 j = 0
  · simpa [frozen,Sage.localTerm,Sage.change,hj] using hn
  by_cases hh : 𝑶 v ∧ 𝑶 𝒖
  · rw [same h hd hc hj hh.1 hh.2,sub_self,abs_zero]
    exact hn
  have hm := Sage.floor hL h hd hc hj v
  have hb : 𝑨⁻¹ ≤ 16*C^2*(edge p w v + edge p w 𝒖) := by
    by_cases h₁ : 𝑶 v
    · have h₂ : ¬𝑶 𝒖 := fun he => hh ⟨h₁,he⟩
      refine (Sage.radial (P:=𝒖) h.width hd.one hm ?_).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (edge_pos ..) (off h.width h₂))
          (by positivity))
      unfold Cove.denom
      linarith only [sq_nonneg (radialIndex w v),sq_nonneg (radialIndex w (𝑺+j))]
    refine (Sage.radial (P:=v) h.width hd.one hm ?_).trans
      (mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg (off h.width h₁) (edge_pos ..))
        (by positivity))
    unfold Cove.denom
    linarith only [sq_nonneg (radialIndex w 𝒖),sq_nonneg (radialIndex w (𝑺+j))]
  have h₀ : 0 ≤ 𝑨⁻¹ := by unfold Cove.denom; positivity
  have small (b : ℝ) (h₁ : |b| ≤ 1) :
      |Sage.change (𝑫 j) b / 𝑨| ≤
        80*C^4*(edge p w v + edge p w 𝒖) := by
    rw [div_eq_mul_inv,abs_mul,abs_of_nonneg h₀]
    exact (mul_le_mul (bounded hd.one (hd.bound _) h₁) hb h₀ (by positivity)).trans_eq (by ring)
  have hl : |Sage.localTerm x p w φ j v| ≤ 80*C^4*(edge p w v + edge p w 𝒖) := by
    rw [Sage.localTerm]
    split
    next hr => exact small _ (far_value h.alpha hr.1)
    rw [abs_zero]
    exact mul_nonneg (by positivity) (add_nonneg (edge_pos ..) (edge_pos ..))
  rw [high_one h hd hj]
  exact (abs_sub ..).trans ((add_le_add (small _ (Sage.unit hp w v)) hl).trans_eq (by ring))

def edgeError (C p : ℝ) :=
  (160*C^4)*(2*(wasteBound (p^6) (1/p)+8*p^6))*(2304*C^2)

theorem tail (hL : 4 ∣ L) (h : 𝑯) (hd : Tame C φ)
    (hc : C ≤ 1/x) (hp : 0 < p) (hl : 1 ≤ p^6*w*L) :
    |Offset.avg w (frozen (L:=L) p w φ)-Offset.avg w (Sage.localTerm (L:=L) x p w φ)| ≤
      edgeError C p := by
  unfold edgeError
  refine Sage.integrate (f:=fun j v => edge p w v + edge p w (other v j))
    h hd.one (by positivity) (by unfold wasteBound; positivity)
    (fun _ _ => tail_bound hL h hd hc hp) ?_
  intro j
  rw [sum_add_distrib,rotated_sum]
  linarith only [collect hL h hl]

end Sage
end Moat
