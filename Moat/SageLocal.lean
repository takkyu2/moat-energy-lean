module

public import Moat.SageFrozen

/-! # Cut the signed correction away from angular and radial tails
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

def localTerm (x p w : ℝ) (φ : Momentum → ℝ) (j v : Site L) :=
  if region x (p^6) (1/p) w v j then
    Sage.change (Offset.endpoint w φ j) (Offset.value w v) / Cove.denom w j v else 0

def tiny (p w : ℝ) (v : Site L) := if v ∈ shell L (p^6*w) then (1:ℝ) else 0

def edge (p w : ℝ) (v : Site L) :=
  waste (p^6) (1/p) w v + tiny p w v

theorem tiny_pos (p w : ℝ) (v : Site L) : 0 ≤ tiny p w v := by
  unfold tiny; split <;> norm_num

theorem edge_pos (p w : ℝ) (v : Site L) : 0 ≤ edge p w v := add_nonneg (waste_pos ..) (tiny_pos ..)

theorem collect (hL : 4 ∣ L) (h : 𝑯) (hl : 1 ≤ p^6*w*L) :
    ∑ v : Site L, edge p w v ≤ (𝜌+8*p^6)*w*𝑉 := by
  simp only [edge,tiny,sum_add_distrib,←sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul,mul_one]
  exact (add_le_add (waste_sum hL h) (shell_card
    (by have hw := h.width; positivity : 0 ≤ p^6*w) hl)).trans_eq (by ring)

theorem off (hw : 0 < w) (hv : ¬Loam.cut p w v) :
    Track.weight w v ≤ edge p w v := by
  by_cases h : 𝑭 v
  · have hh : v ∈ shell L (p^6*w) := mem_shell.mpr
      (le_of_not_ge fun he => hv ⟨h,he⟩)
    refine (Track.weight_le hw v).trans (le_add_of_nonneg_of_le (waste_pos ..) ?_)
    simp [tiny,hh]
  exact le_add_of_le_of_nonneg (le_of_eq (ite_eq_right h).symm) (tiny_pos ..)

omit [NeZero L] in
theorem same (h : 𝑯) (hd : Tame C φ) (hc : C ≤ 1/x)
    (hj : 𝑫 j ≠ 0) (hv : 𝑶 v) (hu : 𝑶 𝒖) :
    frozen p w φ j v = Sage.localTerm x p w φ j v := by
  have hr : region x (p^6) (1/p) w v j := ⟨hv.1,hu.1,end_local h (hd.mono hc) hj⟩
  rw [frozen,Sage.localTerm,ite_eq_left hr,Cress.weight,ite_eq_left hv]
  rfl

end Sage
end Moat
