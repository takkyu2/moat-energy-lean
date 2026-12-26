module

public import Moat.YuccaOrbit
public import Moat.YuccaTriple

/-! # Removing the three dispersion factors from the total correction
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Yucca
open Moat.Chords Moat.Mirror
open Moat.Skein (shiftV tripleSum)
open Moat.Verbena (shiftT fourSum)
variable {L : ℕ} [NeZero L] {I : Type}
    {σ r H D A B : ℝ}
    {F G U : Site L → Site L → Site L → Wave (Space I (Site L))}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
local notation "𝓧" => (Ginkgo.send (fun _ _ => 1) U)
set_option maxHeartbeats 1000000

theorem combine (hσ : 0 < σ) (hr : 0 ≤ r) (hr' : r ≤ 2)
    (hF : Lotus.mass F ≤ A*(𝑽^2*H)) (hG : Lotus.mass G ≤ B*(𝑽^2*H))
    (hU : Lotus.mass U ≤ D*(𝑽^2*H)) :
    Seaweed.excess r σ (F+G) 𝓧 ≤ (160*(A+B)+768*D)*H := by
  have hv := volume_pos L
  have h₁ := (trimer hσ (F+G)).trans (mul_le_mul_of_nonneg_left
    ((Lotus.add F G).trans (add_le_add (mul_le_mul_of_nonneg_left hF zero_le_two)
      (mul_le_mul_of_nonneg_left hG zero_le_two))) (by norm_num))
  have h₂ := (quartet hσ U).trans (mul_le_mul_of_nonneg_left hU (by norm_num))
  have h₃ : 2*r^2 ≤ 8 := by linarith only [pow_le_pow_left₀ hr hr' 2]
  have h₄ : 6*r^3 ≤ 48 := by linarith only [pow_le_pow_left₀ hr hr' 3]
  have h := mul_le_mul_of_nonneg_right h₃ (show
      0 ≤ 𝑽^2*tripleSum (shiftV (PairLog.coefficient σ (F+G))) by
    unfold tripleSum;positivity)
  have g := mul_le_mul_of_nonneg_right h₄ (show
      0 ≤ 𝑽^2*fourSum (shiftT (-Ginkgo.coeff σ 𝓧)) by unfold fourSum;positivity)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hv)
  unfold Seaweed.excess
  linarith only [h,g,h₁,h₂]

end Yucca
end Moat
