module

public import Moat.ElmMoment
public import Moat.VerbenaBill

/-! # Charge the three moments of the four-leg input separately
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Gorse

open Moat.Skein Moat.Mirror
variable {L : ℕ} [NeZero L] {I J K N₀ X : Type}
    [Fintype I] [Fintype J] [Fintype K] [Fintype N₀] [Fintype X]
    {a h d b D M t₁ t₂ t₃ t₄ t₅ t₆ : ℝ}
    {U : Input L J (Wave X)} {T : Input L K (Wave X)} {Q : Input L N₀ (Wave X)}
    {H : Site L → X → ℂ}
local notation "𝑽" => volume L

theorem separate (hm : single d H Q + Skein.pair d H Q + Verbena.triple d H Q ≤ t₆) :
    single d H Q ≤ t₆ ∧ Skein.pair d H Q ≤ t₆ ∧ Verbena.triple d H Q ≤ t₆ := by
  have h₁ : 0 ≤ Verbena.triple d H Q := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => Guard.twice_nonneg _ _
  have h₂ : 0 ≤ Skein.pair d H Q := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    Guard.twice_nonneg _ _
  have h₃ : 0 ≤ single d H Q := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    LocalTest.mass_nonneg _ _
  exact ⟨by linarith only [h₁,h₂,hm],by linarith only [h₁,h₃,hm],by linarith only [h₂,h₃,hm]⟩

def budget (a h b D M t₁ t₂ t₃ t₄ t₅ : ℝ) :=
  Verbena.lossFactor a * (128*h*(4^4*D*t₂+4^6*M*t₄)+(512/h)*
    (4^6*b*t₁ + 4^6*D*t₃ + 4^8*D*t₃ + 4^8*M*t₅ + 4^10*M*t₅ + 4^12*M*t₅))

theorem bill (ha : 0 ≤ a) (hh : 0 < h) (hb : 0 ≤ b) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (h₁ : single d H U ≤ t₁) (h₂ : raw T ≤ t₂)
    (h₃ : single d H T + Skein.pair d H T ≤ t₃)
    (h₄ : raw Q ≤ t₄) (h₅ : single d H Q + Skein.pair d H Q + Verbena.triple d H Q ≤ t₅) :
    Verbena.lossFactor a*Verbena.remainder h d b D M H U T Q ≤
      budget a h b D M t₁ t₂ t₃ t₄ t₅ := by
  obtain ⟨hs,hp,ht⟩ := separate h₅
  have hv : 0 ≤ single d H T := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    LocalTest.mass_nonneg _ _
  have hu : 0 ≤ Skein.pair d H T := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    Guard.twice_nonneg _ _
  have h₆ := (le_add_of_nonneg_right hu).trans h₃
  have h₇ := (le_add_of_nonneg_left hv).trans h₃
  have hf : 0 ≤ Verbena.lossFactor a := by unfold Verbena.lossFactor;positivity
  unfold budget Verbena.remainder
  gcongr

end Gorse
end Moat
