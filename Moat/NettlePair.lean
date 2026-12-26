module

public import Moat.NettleOccupied

/-! # Comparison with a localized test vector after removal of tagged sites
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Nettle
open Moat.Crush Moat.Truncated
variable {L N M : ℕ} [NeZero L] {u : Repulsion} {ψ φ : Wave (Site L)}
    {a b μ : ℝ} {j : Occ (Site L)} {x : Site L}
local notation "𝑲" => Site L
local notation "𝑿" => Wave (Site L)
local notation "𝑽" => volume L
open Moat.Mirror Moat.Aegis
variable {I : Type} [Fintype I] [Nonempty I] {r A B E : ℝ}
    {F : Finset (Site L)} {D : Site L → Wave (Site L)}
local notation "𝒀" => Wave (Space I 𝑲)
variable {W : Site L → Wave (Space I (Site L))}
local notation "𝔅" => (∑ x, ‖D x‖^2)
local notation "𝔇" => (fun x => record I r (D x))
local notation "𝑯₀" => main I r (∅ : Finset 𝑲)
local notation "𝑹" => record I r
variable {Z : Site L → Wave (Space I (Site L))} {S : Finset (Site L)}

theorem paired (hr : 1 < r) (ht : Localized S D)
    (hs : ∀ x ∈ S, Z x = 0)
    (hw : ∑ x, ‖lower (𝑯₀ x) (Z x)‖^2 ≤ A)
    (hz : ∑ x, ‖Z x‖^2 ≤ B) (hd : ∑ x, ‖W x-Z x‖^2 ≤ E) :
    |test r W D| ≤ (√A + √(r-1)*√B + √E)*√𝔅 := by
  have h (x : 𝑲) : |(⟪W x,𝔇 x⟫_ℂ).re| ≤
      (‖lower (𝑯₀ x) (Z x)‖*‖D x‖ + √(r-1)*(‖Z x‖*‖D x‖)) +
      ‖W x-Z x‖*‖D x‖ := by
    have hl : |(⟪Z x,𝔇 x⟫_ℂ).re| ≤ (‖lower (𝑯₀ x) (Z x)‖+√(r-1)*‖Z x‖)*‖D x‖ := by
      by_cases h : x ∈ S
      · simp [hs x h]
      exact point hr (ht x h).1 (ht x h).2 _
    have h₁ := (Complex.abs_re_le_norm ⟪W x-Z x,𝔇 x⟫_ℂ).trans (norm_inner_le_norm ..)
    rw [preserve I hr,inner_sub_left,Complex.sub_re] at h₁
    rw [add_mul,mul_assoc] at hl
    simpa only [sub_add_cancel,add_comm (‖W x-Z x‖*‖D x‖)] using
      (abs_add_le ((⟪W x,𝔇 x⟫_ℂ).re-(⟪Z x,𝔇 x⟫_ℂ).re) (⟪Z x,𝔇 x⟫_ℂ).re).trans
        (add_le_add h₁ hl)
  have h₁ := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=univ) fun x _ => h x)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum] at h₁
  refine h₁.trans ?_
  have h₂ (u : 𝑲 → ℝ) {p : ℝ} (hu : ∑ x, u x^2 ≤ p) :
      ∑ x, u x*‖D x‖ ≤ √p*√𝔅 :=
    (Real.sum_mul_le_sqrt_mul_sqrt ..).trans (mul_le_mul_of_nonneg_right
      (sqrt_le_sqrt hu) (sqrt_nonneg _))
  rw [add_mul,add_mul,mul_assoc (√(r-1))]
  exact add_le_add (add_le_add (h₂ _ hw)
    (mul_le_mul_of_nonneg_left (h₂ _ hz) (sqrt_nonneg _))) (h₂ _ hd)

end Nettle
end Moat
