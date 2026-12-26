module

public import Moat.CutbackRate

/-! # Ordering the annulus, the large tip radius, and the narrow packet width
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cutback
open Moat.Chords Moat.Patchwork
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
open Moat.Spectral Moat.Dual Moat.Localized Moat.Cloud
variable {I : Type} [Fintype I] {P Q X Y E h D : ℝ} {z : Site L}
    {f : I → Site L → ℝ} {g : J → Site L → ℝ}
    {N : ℕ} {σ : Repulsion} {ψ : Wave (Site L)} {S R : Finset (Site L)}
variable {a b R₁ R₂ : ℝ} {M : Family L I J}
open Moat.Ascent
variable {x Z₀ Λ H B₀ c : ℝ}

def amount (H c A : ℝ) := 180*A*√H*c*(1+c)

theorem price_le (hc : 0 ≤ c) (hA : 0 ≤ A) (hb : 0 < B₀)
    (h₀ : B₀ ≤ Λ) (h₁ : R₁*Λ ≤ 1) (h₂ : R₂*B₀^2 ≤ Λ) (H : ℝ) :
    price H c A R₁ R₂ Λ B₀ ≤ amount H c A / B₀ := by
  have ha := hb.trans_le h₀
  have hu : √(R₁*Λ) ≤ 1 := (sqrt_le_sqrt h₁).trans_eq sqrt_one
  have hv : √(R₂*Λ) ≤ Λ/B₀ := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [div_pow,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h₂ ha.le]
  have hw : (√(R₂*Λ)+c)/Λ ≤ (1+c)/B₀ := by
    rw [div_le_div_iff₀ ha hb]
    linarith only [(le_div_iff₀ hb).mp hv,mul_le_mul_of_nonneg_left h₀ hc]
  have hi := div_le_div_of_nonneg_right (add_le_add hu (le_refl c)) hb.le
  unfold price scale amount
  convert add_le_add (mul_le_mul_of_nonneg_left hw (show 0 ≤ 160*A*√H*c by positivity))
    (mul_le_mul_of_nonneg_left hi (show 0 ≤ 20*A*√H*c by positivity)) using 1 <;> ring

theorem choose (H : ℝ) (hc : 0 < c) (hA : 0 < A) (ht : 0 < t) :
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ R₂ : ℝ, 0 < R₂ → ∃ Λ : ℝ, B₀ ≤ Λ ∧
      ∀ R₁ : ℝ, 0 < R₁ → R₁*Λ ≤ 1 → price H c A R₁ R₂ Λ B₀ ≤ t := by
  let b := max 1 (amount H c A/t)
  have hb : 1 ≤ b := le_max_left _ _
  refine ⟨b,hb,fun r _ => ⟨max b (r*b^2),le_max_left _ _,fun _ _ h => ?_⟩⟩
  exact (price_le hc.le hA.le (zero_lt_one.trans_le hb) (le_max_left _ _) h
    (le_max_right ..) H).trans ((div_le_iff₀' (zero_lt_one.trans_le hb)).mpr
      ((div_le_iff₀ ht).mp (le_max_right ..)))

end Cutback
end Moat
