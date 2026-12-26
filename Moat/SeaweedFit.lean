module

public import Moat.SeaweedBill
public import Moat.SeaweedCosts

/-! # The same localized two-creation approximation in joint duality
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Seaweed

open Moat.Mirror Moat.Spectral Moat.Skein Moat.Aegis
open Moat.Chords
open Moat.Ginkgo (send both transport cubic coeff weightedSum square)
variable {L : ℕ} [NeZero L] {I : Type} [Fintype I] [Nonempty I]
    {S : Finset (Site L)} {r a σ : ℝ} {ψ : Wave (Site L)}
    {Y P : Site L → Site L → Site L → Wave (Space I (Site L))}
    {F : Site L → Site L → Wave (Space I (Site L))}
    {T : Verbena.Four L (Wave (Space I (Site L)))}
local notation "𝑲" => Site L
local notation "𝑿" => Wave (Space I (Site L))
local notation "𝑯" => main I r S
local notation "𝑽" => volume L
set_option maxHeartbeats 1000000

variable {i : I}
local notation "𝑨" => send (fun _ _ => 1) P

variable {J K N : Type} [Fintype J] [Fintype K] [Fintype N]
    {B D M d e : ℝ} {A : Skein.Symbol L J} {C : Skein.Symbol L K} {G : Verbena.Symbol L N}
    {U : Skein.Input L J (Wave (Space I (Site L)))} {R : Skein.Input L K (Wave (Space I (Site L)))}
    {Q : Skein.Input L N (Wave (Space I (Site L)))}


variable {C' : Skein.Symbol L K} {b₁ A₁ G₁ J₁ t : ℝ}
    {Y₀ : Site L → Site L → Site L → Wave (Space I (Site L))}
    {D₁ : Site L → Wave (Site L)}
local notation "𝓗" => (Verbena.remainder e d B D M 𝑯 U R Q)
local notation "𝓔" => (r*directPrice a F + r^2*PairLog.weighted a σ Y +
    r^3*weightedSum a σ T + Verbena.lossFactor a*𝓗)
local notation "𝓦" => (combined 𝑯 F (PairLog.coefficient σ Y) - cubic 𝑯 (coeff σ T))
set_option maxHeartbeats 2200000
def fit (r σ : ℝ) (S : Finset 𝑲) (D₁ : 𝑲 → Wave 𝑲)
    (Y₀ : 𝑲 → 𝑲 → 𝑲 → 𝑿) (A₁ G₁ : ℝ) :=
  ∃ K : Finset 𝑲, Nettle.Localized K D₁ ∧ ∃ Z : 𝑲 → 𝑿, (∀ x ∈ K, Z x = 0) ∧
    ∑ x, ‖lower (main I r (∅ : Finset 𝑲) x) (Z x)‖^2 ≤ A₁ ∧
    ∑ x, ‖Nettle.response S (combined (main I r S) 0 (PairLog.coefficient σ Y₀)) x-Z x‖^2 ≤ G₁

def excess (r σ : ℝ) (Y : 𝑲 → 𝑲 → 𝑲 → 𝑿) (T : Verbena.Four L 𝑿) :=
  2*r^2*tripleSum (shiftV (PairLog.coefficient σ Y)) +
  6*r^3*Verbena.fourSum (Verbena.shiftT (-coeff σ T))

omit [Nonempty I] in
theorem limit (ha : 0 ≤ a) (hr : 1 < r) (ht : ∀ k p, F k p ≠ 0 → height k ≤ t)
    (he : 0 < e) (hB : 0 ≤ B) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hj : excess r σ (Y-Y₀) T ≤ J₁) :
    r*singleSum (shiftF F) + 2*r^2*tripleSum (shiftV (PairLog.coefficient σ (Y-Y₀))) +
      6*r^3*Verbena.fourSum (Verbena.shiftT (-coeff σ T)) +
      34*4^12*𝓗 ≤ t^2*𝓔+J₁+34*4^12*(Verbena.lossFactor a*𝓗) := by
  have hr₀ := (zero_lt_one.trans hr).le
  have h₀ : 0 ≤ 𝓗 := rest he hB hD hM
  have h₁ : 𝓗 ≤ Verbena.lossFactor a*𝓗 := by
    apply le_mul_of_one_le_left h₀
    unfold Verbena.lossFactor
    exact le_add_of_nonneg_right (by positivity)
  have h₂ : r*directPrice a F ≤ 𝓔 := by
    rw [add_assoc (r*directPrice a F)]
    exact le_trans (le_add_of_nonneg_right (positive (Y:=Y) ha hr σ T))
      (le_add_of_nonneg_right (h₀.trans h₁))
  have hh := (mul_le_mul_of_nonneg_left (front ha ht) hr₀).trans
    ((mul_left_comm r (t^2) _).le.trans (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)))
  rw [add_assoc (r*singleSum _)]
  exact add_le_add (add_le_add hh hj) (mul_le_mul_of_nonneg_left h₁ (by positivity))

end Seaweed
end Moat
