module

public import Moat.DillSample

/-! # Two-momentum modulus for the unsmoothed four-body profile
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Dill
open Moat.Contour Moat.Transfer
open Moat.LZ hiding gap
variable {C H D x w a p r : ℝ} {β : Transfer.Point → ℝ}
    {v q : Momentum} {t : ℝ}
set_option maxHeartbeats 800000
set_option exponentiation.threshold 6000

open Moat.Chords Moat.Shear Moat.Tiles Moat.Ribbon Moat.Balsa
variable {L : ℕ} [NeZero L] {i o : Bool} {k u l m j ζ v₀ : Site L}
    {e τ δ θ b h : ℝ} {A Z W : Finset (Site L)}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
local notation "𝑺" => spin L o i

local notation "𝑫" => Offset.location
local notation "𝒄" => (C*w)

theorem modulus (h : Tame C β) (hw : 0 < w) (hw' : C*w ≤ 1/16)
    (he : e ≤ 1/16) (hk : gap j k ≤ e) (hu : gap u l ≤ e)
    (hp : sample w β o i j u ≠ 0) :
    |sample w β o i j u - sample w β o i k l| ≤ C*(12*e/w) := by
  have hw₁ : w ≤ 1 := by linarith only [hw',le_mul_of_one_le_left hw.le h.one]
  have h₀ := (gap_nonneg ..).trans hk
  have hk' : gap (𝑺 j) (𝑺 k) ≤ e := (spin_gap ..).trans_le hk
  have hu' : gap (𝑺 u) (𝑺 l) ≤ e := (spin_gap ..).trans_le hu
  have hu₁ : height (𝑺 u) ≤ 1/16 := (spin_height ..).trans_le ((radial h hw hp).2.trans hw')
  have hl : height (𝑺 l) ≤ 1/8 := by
    linarith only [change_g (𝑺 l) (𝑺 u),gap_comm (𝑺 l) (𝑺 u),hu',he,hu₁]
  have h₁ : ‖𝑫 w (𝑺 j) - 𝑫 w (𝑺 k)‖ ≤ 12*e/w := by
    rw [Offset.location,Offset.location,←smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hw),div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      ((Tansy.near ((small h hw hp).trans (by linarith only [hw'])) _).trans
        (mul_le_mul_of_nonneg_left hk' (by norm_num))) (by positivity)
  have h₂ : ‖land (𝑺 u) - land (𝑺 l)‖ ≤ 12*e/w := by
    refine (close (by linarith only [hu₁] : height (𝑺 u) ≤ 1/8) hl).trans ?_
    exact (mul_le_mul_of_nonneg_left hu' (by norm_num : (0:ℝ) ≤ 12)).trans
      ((le_div_iff₀ hw).mpr (mul_le_of_le_one_right (by positivity) hw₁))
  have h₃ := (radial_step hw (𝑺 u) (𝑺 l)).trans
    (div_le_div_of_nonneg_right (by linarith only [hu',h₀] : gap (𝑺 u) (𝑺 l) ≤ 12*e) hw.le)
  refine (h.change (point w (𝑺 j) (𝑺 u)) (point w (𝑺 k) (𝑺 l))).trans
    (mul_le_mul_of_nonneg_left ?_ h.pos.le)
  rw [Prod.norm_def,Prod.norm_def]
  refine max_le h₁ (max_le h₂ ?_)
  change ‖radialIndex w (𝑺 u)-radialIndex w (𝑺 l)‖ ≤ _
  rw [Real.norm_eq_abs]
  exact h₃

theorem change (h : Tame C β) (hw : 0 < w) (hw' : C*w ≤ 1/16)
    (he : e ≤ 1/16) (hk : gap j k ≤ e) (hu : gap u l ≤ e) (o i : Bool) :
    |sample w β o i j u - sample w β o i k l| ≤ C*(12*e/w) := by
  by_cases hp : sample w β o i j u = 0
  · by_cases hq : sample w β o i k l = 0
    · rw [hp,hq,sub_zero,abs_zero]
      have := h.pos
      have he₀ := (gap_nonneg ..).trans hk
      positivity
    rw [abs_sub_comm]
    exact modulus h hw hw' he ((gap_comm ..).trans_le hk) ((gap_comm ..).trans_le hu) hq
  exact modulus h hw hw' he hk hu hp

end Dill
end Moat
