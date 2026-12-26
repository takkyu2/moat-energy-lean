module

public import Moat.AvensCenter

/-! # Approximation of an axial signal by the narrow frame
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Avens
open Moat.Chords Moat.Spectral Moat.Pane Moat.Axial Moat.Sieve
variable {L : ℕ} [NeZero L] {x y z k m : Site L} {a b d e r s : ℝ}
    {Z W : Finset (Site L)} {σ : Site L → ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "𝑲" => Site L
local notation "𝒲" => Axial.window
set_option maxHeartbeats 900000

open Moat.LocalTest Moat.Mimosa
variable {X J : Type} [Fintype X] [Fintype J]
    {P Q : Site L → Bool × J → X → ℂ} {o : Bool} {ha : 0 < a}
local notation "𝑿" => Wave X
set_option maxHeartbeats 1400000

open Moat.Valve
variable {B C : Bool × J → X → ℂ}
variable {v w : Site L → Wave X}

local notation "𝑱" => Axial.Label L
variable {U : Site L → Axial.Label L → E}


theorem projection (hw : Frame s W) (hz : Frame r Z) (b : ℝ)
    (U : 𝑲 → 𝑱 → E) (k : 𝑲) (Y : E) :
    ∑ m, ‖(b:ℂ) • fourier (fun x => form W Z U x m) k - (entry W m k:ℂ) • Y‖^2 ≤
      2*(∑ j, ‖(b:ℂ) • fourier (fun y => U y j) k - (Axial.pair Z j k:ℂ) • Y‖^2) +
      2*10^12*(s/r)*‖Y‖^2 := by
  have hr := hz.1
  let u := fun j => fourier (fun y => U y j) k
  let D := 2*(∑ j, ‖(b:ℂ) • u j - (Axial.pair Z j k:ℂ) • Y‖^2) +
      2*10^12*(s/r)*‖Y‖^2
  refine le_trans (b:=∑ m, (entry W m k)^2 * D) (sum_le_sum fun m _ => ?_) ?_
  · rw [frequency,smul_comm (b:ℂ),←smul_sub,norm_smul,mul_pow,Complex.norm_real,
      Real.norm_eq_abs,sq_abs]
    by_cases h : entry W m k = 0
    · rw [h,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_mul]
    refine mul_le_mul_of_nonneg_left ((near_frame hz b m k u Y).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)))) (sq_nonneg _)
    have hs := hw.1
    field_simp
    linarith only [live hw h,hs]
  · rw [←sum_mul,exact_sum hw,one_mul]

end Avens
end Moat
