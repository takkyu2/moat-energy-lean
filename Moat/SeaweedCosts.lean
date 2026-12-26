module

public import Moat.SeaweedShift

/-! # Separating the dispersion error in the normal ordering estimate
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Seaweed
open Moat.Verbena
open Moat.Twill
variable {L : ℕ} [NeZero L] {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y z k p q : Site L} {a b d t B : ℝ} {n : ℕ}

variable {X : Type} [Fintype X] {H : Site L → X → ℂ}
    {F : Site L → Site L → Wave X} {V : Site L → Site L → Site L → Wave X}
    {T : Site L → Site L → Site L → Site L → Wave X} {r e : ℝ}

open Moat.Skein (pad singleSum tripleSum raw single pair combined)
open Moat.Ginkgo (cubic)
variable {J K : Type} [Fintype J] [Fintype K]
    {A : Skein.Symbol L I} {C : Skein.Symbol L J} {G : Symbol L K}
    {U : Input L I (Wave X)} {R : Input L J (Wave X)} {Q : Input L K (Wave X)}
    {D M σ : ℝ}
set_option maxHeartbeats 1100000

open Moat.Skein (shiftF shiftV directPrice)
open Moat.Ginkgo (coeff weightedSum)
open Moat.Chords
omit [Fintype X] in
theorem front (ha : 0 ≤ a) (ht : ∀ k p, F k p ≠ 0 → height k ≤ t) :
    singleSum (shiftF F) ≤ t^2*directPrice a F := by
  have h : singleSum (shiftF F) ≤ t^2 * singleSum F := by
    simp only [singleSum,shiftF,mul_sum,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
    refine sum_le_sum fun k _ => sum_le_sum fun p _ => ?_
    by_cases hz : F k p = 0
    · simp [hz]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (height_nonneg _) (ht k p hz) 2)
      (sq_nonneg _)
  rw [Skein.direct_price]
  exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (mul_nonneg ha (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))) (sq_nonneg _))

theorem rest (he : 0 < e) (hB : 0 ≤ B) (hD : 0 ≤ D) (hM : 0 ≤ M) :
    0 ≤ Verbena.remainder e d B D M H U R Q := by
  have h₁ : 0 ≤ Verbena.triple d H Q := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => Guard.twice_nonneg _ _
  have h₂ {W : Type} [Fintype W] (T : Input L W (Wave X)) : 0 ≤ Skein.pair d H T :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => Guard.twice_nonneg _ _
  have h₃ {W : Type} [Fintype W] (T : Input L W (Wave X)) : 0 ≤ single d H T :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => LocalTest.mass_nonneg _ _
  have h₄ := h₂ R
  have h₅ := h₂ Q
  have h₆ := h₃ U
  have h₇ := h₃ R
  have h₈ := h₃ Q
  unfold Verbena.remainder Skein.raw
  positivity

omit [Fintype X] in
theorem positive {Y : Site L → Site L → Site L → Wave X}
    (ha : 0 ≤ a) (hr : 1 < r) (σ : ℝ) (T : Four L (Wave X)) :
    0 ≤ r^2*PairLog.weighted a σ Y + r^3*weightedSum a σ T := by
  have hr' := zero_lt_one.trans hr
  unfold PairLog.weighted PairLog.total weightedSum Ginkgo.total
  positivity

end Seaweed
end Moat
