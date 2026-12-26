module

public import Moat.AvensForm

/-! # Control the error from evaluating the pair frame at a cell center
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


theorem shift (hz : Frame r Z) (k m : 𝑲) :
    ∑ j, (Axial.pair Z j k - Axial.pair Z j m)^2 ≤ 4*(10^10*gap k m/r) := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, ∑ j, (2*((entry Z i k-entry Z i m)^2*(entry Z j k)^2) +
        2*((entry Z i m)^2 * (entry Z j k-entry Z j m)^2)) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      simp only [Axial.pair]
      linarith only [sq_nonneg ((entry Z i k-entry Z i m)*entry Z j k -
        entry Z i m*(entry Z j k-entry Z j m))]
    _ ≤ _ := by
      simp only [sum_add_distrib,←mul_sum,exact_sum hz,mul_one]
      rw [←sum_mul,exact_sum hz,one_mul]
      linarith only [Maple.entries hz k m]

theorem synth (hz : Frame r Z) (b : ℝ) (m : 𝑲) (u : 𝑱 → E) (Y : E) :
    ‖(b:ℂ) • (∑ j, (Axial.pair Z j m:ℂ) • u j) - Y‖^2 ≤
      ∑ j, ‖(b:ℂ) • u j - (Axial.pair Z j m:ℂ) • Y‖^2 := by
  have he : (∑ j, (Axial.pair Z j m:ℂ) • ((b:ℂ) • u j - (Axial.pair Z j m:ℂ) • Y)) =
      (b:ℂ) • (∑ j, (Axial.pair Z j m:ℂ) • u j) - Y := by
    simp only [smul_sub,sum_sub_distrib,smul_sum,smul_comm (b:ℂ)]
    congr 1
    simp only [smul_smul,←sq,←Finset.sum_smul,←Complex.ofReal_pow,
      ←Complex.ofReal_sum,double_sum hz,Complex.ofReal_one,one_smul]
  rw [←he]
  refine (Lagoon.dual _ _).trans ?_
  rw [double_sum hz,one_mul]

theorem near_frame (hz : Frame r Z) (b : ℝ) (m k : 𝑲) (u : 𝑱 → E) (Y : E) :
    ‖(b:ℂ) • (∑ j, (Axial.pair Z j m:ℂ) • u j) - Y‖^2 ≤
      2*(∑ j, ‖(b:ℂ) • u j - (Axial.pair Z j k:ℂ) • Y‖^2) +
      8*(10^10*gap k m/r)*‖Y‖^2 := by
  apply (synth hz b m u Y).trans
  have h := mul_le_mul_of_nonneg_right (shift hz k m) (sq_nonneg ‖Y‖)
  rw [show (8:ℝ)*(10^10*gap k m/r)*‖Y‖^2 =
    2*(4*(10^10*gap k m/r)*‖Y‖^2) by ring]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by norm_num)))
  rw [sum_mul,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have he := Skein.add_le ((b:ℂ) • u j - (Axial.pair Z j k:ℂ) • Y)
    (((Axial.pair Z j k - Axial.pair Z j m:ℝ):ℂ) • Y)
  rw [norm_smul (((_:ℝ):ℂ)) Y,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at he
  rw [Complex.ofReal_sub,sub_smul,sub_add_sub_cancel] at he
  exact he

end Avens
end Moat
